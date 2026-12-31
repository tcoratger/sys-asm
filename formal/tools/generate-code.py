#!/usr/bin/env python3
"""Write the bytecodes that the proofs read, and the offsets of their labels, as Lean."""

import argparse
import hashlib
import re
import sys
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT.parent
CODE_LEAN = ROOT / "PqRegistrationsFv/Code.lean"
LAYOUT_LEAN = ROOT / "PqRegistrationsFv/Layout.lean"

# A label line of a geas source: a name and a colon, then maybe a comment.
LABEL = re.compile(r"^\s*([a-z_][a-z0-9_]*):\s*(;.*)?$")


@dataclass(frozen=True)
class Code:
    """One bytecode of the repository, and the source whose labels it carries."""

    # The name of the Lean namespace, and of the definitions.
    space: str
    name: str
    hex_file: str
    # The code in a few words, for the docstrings of its size and its number.
    what: str
    # The first line of the docstring of the code.
    doc: str
    # The geas source of the runtime code, when the proofs read its labels.
    source: str | None


CODES = [
    Code(
        "Validator",
        "CODE",
        "bytecode/pq_validator_registrations/main.hex",
        "validator runtime code",
        "The runtime code of the validator contract.",
        "src/pq_validator_registrations/main.eas",
    ),
    Code(
        "Validator",
        "INITCODE",
        "bytecode/pq_validator_registrations/ctor.hex",
        "validator initcode",
        "The initcode of the validator contract: a constructor, then the runtime code.",
        None,
    ),
    Code(
        "Builder",
        "CODE",
        "bytecode/pq_builder_registrations/main.hex",
        "builder runtime code",
        "The runtime code of the builder contract.",
        "src/pq_builder_registrations/main.eas",
    ),
    Code(
        "Builder",
        "INITCODE",
        "bytecode/pq_builder_registrations/ctor.hex",
        "builder initcode",
        "The initcode of the builder contract: a constructor, then the runtime code.",
        None,
    ),
    Code(
        "Verifier",
        "CODE",
        "bytecode/lean-xmss/leanxmss.hex",
        "verifier runtime code",
        "The runtime code of the leanXMSS verifier, vendored from lean-xmss.",
        None,
    ),
]


def read_hex(path: Path) -> bytes:
    """The bytes of a hex file, with or without a 0x prefix."""
    return bytes.fromhex(path.read_text().strip().removeprefix("0x"))


def jump_destinations(code: bytes) -> list[int]:
    """The offsets of the JUMPDEST opcodes, skipping the data of PUSH1 to PUSH32."""
    offsets: list[int] = []
    i = 0
    while i < len(code):
        op = code[i]
        if op == 0x5B:
            offsets.append(i)
        # PUSHn carries n bytes of data, which are no opcodes.
        i += 1 + (op - 0x5F if 0x60 <= op <= 0x7F else 0)
    return offsets


def labels(source: Path) -> list[str]:
    """The labels of a geas source, in order."""
    return [m.group(1) for line in source.read_text().splitlines() if (m := LABEL.match(line))]


def camel(label: str) -> str:
    """A snake-case label in lower camel case."""
    head, *rest = label.split("_")
    return head + "".join(part.capitalize() for part in rest)


def code_lean() -> str:
    """The text of `Code.lean`."""
    out = [
        "module",
        "",
        "public import EthLib.Execution.Proofs.Evm.Logic.NatCode",
        "",
        "/-!",
        "# The bytecodes of the two registration contracts, and of the verifier they call",
        "",
        "- `formal/tools/generate-code.py` writes this file from `bytecode/`, and CI checks it.",
        "- One big-endian number holds each code, so a fact about a byte costs the same everywhere.",
        "-/",
        "",
        "@[expose] public section",
        "",
        "namespace PqRegistrationsFv",
        "",
        "open EthLib.Execution.Evm.Logic",
    ]
    for code in CODES:
        data = read_hex(REPO / code.hex_file)
        digest = hashlib.sha256(data).hexdigest()
        out += [
            "",
            f"/-- The size of the {code.what}: {len(data)} bytes. -/",
            f"def {code.space}.{code.name}_SIZE : Nat := {len(data)}",
            "",
            f"/-- The {code.what} as one number, the first byte highest. -/",
            f"def {code.space}.{code.name}_NUMBER : Nat :=",
            f"  -- Its SHA-256 is `{digest}`.",
            f"  0x{data.hex()}",
            "",
            f"/-- {code.doc}",
            "",
            f"It is `{code.hex_file}`. -/",
            f"def {code.space}.{code.name} : ByteArray :=",
            f"  NatCode.ofNat {code.space}.{code.name}_NUMBER {code.space}.{code.name}_SIZE",
        ]
    out += ["", "end PqRegistrationsFv", ""]
    return "\n".join(out)


def layout_lean() -> str:
    """The text of `Layout.lean`: the offset of each label of each runtime code."""
    out = [
        "module",
        "",
        "/-!",
        "# The offsets of the labels of the two runtime codes",
        "",
        "- `formal/tools/generate-code.py` writes this file from `src/` and `bytecode/`.",
        "- The proofs name each jump destination here, so a change of the code moves no literal.",
        "-/",
        "",
        "@[expose] public section",
        "",
        "namespace PqRegistrationsFv",
    ]
    for code in CODES:
        if code.source is None:
            continue
        names = labels(REPO / code.source)
        offsets = jump_destinations(read_hex(REPO / code.hex_file))
        # geas puts one JUMPDEST at each label, in the order of the source.
        if len(names) != len(offsets):
            sys.exit(f"{code.source}: {len(names)} labels but {len(offsets)} jump destinations")
        for name, offset in zip(names, offsets, strict=True):
            out += [
                "",
                f"/-- The offset of the label `{name}` of `{code.source}`. -/",
                f"def {code.space}.Layout.{camel(name)} : Nat := {offset:#x}",
            ]
    out += ["", "end PqRegistrationsFv", ""]
    return "\n".join(out)


def main() -> None:
    """Write the two files, or with `--check` fail when they differ from what they should hold."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check the files instead of writing them")
    args = parser.parse_args()
    files = {CODE_LEAN: code_lean(), LAYOUT_LEAN: layout_lean()}
    stale = [path for path, text in files.items() if not path.exists() or path.read_text() != text]
    if args.check:
        for path in stale:
            print(f"{path.relative_to(REPO)} is stale: run formal/tools/generate-code.py", file=sys.stderr)
        sys.exit(1 if stale else 0)
    for path in stale:
        path.write_text(files[path])


if __name__ == "__main__":
    main()
