#!/usr/bin/env python3
"""Write the bytecodes that the proofs read, and the offsets of their labels, as Lean."""

import argparse
import hashlib
import json
import re
import sys
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT.parents[1]
CODE_LEAN = ROOT / "DepositFv/Code.lean"
LAYOUT_LEAN = ROOT / "DepositFv/Layout.lean"
BLOCKS_LEAN = ROOT / "DepositFv/Blocks.lean"

# A label line of a geas source: a name and a colon, then maybe a comment.
LABEL = re.compile(r"^\s*([A-Za-z_][A-Za-z0-9_]*):\s*(;.*)?$")
# An include, the start of a macro of several lines, and a call of a macro.
INCLUDE = re.compile(r'^\s*#include\s+"([^"]+)"')
MACRO = re.compile(r"^\s*#define\s+%(\w+)[^{]*\{\s*$")
CALL = re.compile(r"^\s*%(\w+)")


@dataclass(frozen=True)
class Code:
    """One bytecode of the repository."""

    # The name of the Lean definitions.
    name: str
    hex_file: str
    # The code in a few words, for the docstrings of its size and its number.
    what: str
    # The first line of the docstring of the code.
    doc: str


RUNTIME_CODE = Code(
    "CODE",
    "bytecode/deposit/main.hex",
    "runtime code",
    "The runtime code of the deposit contract.",
)
INITCODE = Code(
    "INITCODE",
    "bytecode/deposit/ctor.hex",
    "initcode",
    "The initcode of the deposit contract: a constructor, then the runtime code.",
)

# The geas source of the runtime code, whose labels the proofs read.
RUNTIME_SOURCE = "src/deposit/main.eas"

# The commit of the proof of the System Registry, as `lakefile.lean` pins it.
REGISTRY_PROOF = "b727ba7bd47580055af4d5f3cbf5d2d98528662a"

# The SHA-256 of the bytes that the proof covers, from its `SystemRegistryFv/Code.lean`.
REGISTRY_SHA256 = {
    "bytecode/registry/main.hex": "6ef0d8bff59875a6983eed5a9c416af6eff94a96ab1ce0e721581bfdb505a9b5",
    "bytecode/registry/ctor.hex": "f44890ab36f0c4b84743d98989d6eb563e3e2c78c0c7a7125b30c339b5992931",
}


@dataclass(frozen=True)
class Block:
    """A run of opcodes that the runtime code repeats, with other data in some of its pushes."""

    # The name of the Lean definitions.
    name: str
    # What the block does, for its docstring.
    doc: str
    size: int
    # The offset of each copy in the runtime code.
    copies: tuple[int, ...]


# The offsets of the copies; the kernel checks each copy against the code.
BLOCKS = [
    Block(
        "PAY",
        "The check of the amount against 1 ETH and the value.",
        83,
        (0x062, 0x274, 0x485, 0x582, 0x8E9),
    ),
    Block(
        "COUNT",
        "The check of the inhibitor and of the count, then one more payment.",
        24,
        (0x0B5, 0x2C7, 0x4D8, 0x5D5, 0x93C),
    ),
    Block(
        "DIGEST",
        "The hash of a configuration, written to memory.",
        54,
        (0x0CD, 0x2DF, 0x7AF, 0x9C7),
    ),
    Block(
        "VERIFY",
        "The call of the verifier, and the check of its answer.",
        151,
        (0x103, 0x315, 0x7F2),
    ),
    Block(
        "LOOKUP",
        "The hash of a key, and the read of its word in the registry.",
        115,
        (0x19A, 0x3AC, 0x4F0, 0x5ED, 0x734, 0x954),
    ),
    Block("UNUSED", "The check that the word of a key is 0.", 8, (0x20D, 0x41F, 0x7A7)),
    Block("USED", "The check that the word of a key is 1.", 11, (0x563, 0x660)),
    Block(
        "WRITE",
        "The write of a word to a key in the registry.",
        72,
        (0x217, 0x429, 0x88D, 0xA15),
    ),
    Block(
        "RECORD",
        "The log of the start of the input, and the end of the call.",
        10,
        (0x25F, 0x471, 0x56E, 0x66B, 0x8D5),
    ),
    Block("REJECT", "The revert with no output.", 4, (0x71D,)),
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
    """The labels of a geas source in the order of the bytecode, with its includes and macros."""
    macros: dict[str, list[tuple[str, str]]] = {}

    def expand(items: list[tuple[str, str]]) -> list[str]:
        # A macro puts its labels where it is called, and may call other macros.
        return [
            label
            for kind, name in items
            for label in ([name] if kind == "label" else expand(macros.get(name, [])))
        ]

    def read(path: Path) -> list[str]:
        found: list[str] = []
        body: list[tuple[str, str]] | None = None
        for line in path.read_text().splitlines():
            if m := INCLUDE.match(line):
                found += read(path.parent / m.group(1))
            elif m := MACRO.match(line):
                body = macros[m.group(1)] = []
            elif line.startswith("}"):
                body = None
            else:
                if m := LABEL.match(line):
                    item = ("label", m.group(1))
                elif m := CALL.match(line):
                    item = ("call", m.group(1))
                else:
                    continue
                if body is None:
                    found += expand([item])
                else:
                    body.append(item)
        return found

    return read(source)


def camel(label: str) -> str:
    """A snake-case label in lower camel case."""
    head, *rest = label.split("_")
    return head.lower() + "".join(part.capitalize() for part in rest)


def code_lean() -> str:
    """The text of `Code.lean`."""
    out = [
        "module",
        "",
        "public import EthLib.Execution.Proofs.Evm.Logic.NatCode",
        "",
        "/-!",
        "# The bytecodes of the deposit contract",
        "",
        "- `tools/generate-code.py` writes this file from `bytecode/`, and CI checks it.",
        "- One big-endian number holds each code, so a fact on a byte costs the same everywhere.",
        "-/",
        "",
        "@[expose] public section",
        "",
        "namespace DepositFv",
        "",
        "open EthLib.Execution.Evm.Logic",
    ]
    for code in (RUNTIME_CODE, INITCODE):
        data = read_hex(REPO / code.hex_file)
        digest = hashlib.sha256(data).hexdigest()
        out += [
            "",
            f"/-- The size of the {code.what}: {len(data)} bytes. -/",
            f"def {code.name}_SIZE : Nat := {len(data)}",
            "",
            f"/-- The {code.what} as one number, the first byte highest. -/",
            f"def {code.name}_NUMBER : Nat :=",
            f"  -- Its SHA-256 is `{digest}`.",
            f"  0x{data.hex()}",
            "",
            f"/-- {code.doc}",
            "",
            f"It is `{code.hex_file}`. -/",
            f"def {code.name} : ByteArray :=",
            f"  NatCode.ofNat {code.name}_NUMBER {code.name}_SIZE",
        ]
    out += ["", "end DepositFv", ""]
    return "\n".join(out)


def layout_lean() -> str:
    """The text of `Layout.lean`: the offset of each label of the runtime code."""
    out = [
        "module",
        "",
        "/-!",
        "# The offsets of the labels of the runtime code",
        "",
        "- `tools/generate-code.py` writes this file from `src/` and `bytecode/`.",
        "- The proofs name each jump destination here, so a change of the code moves no literal.",
        "-/",
        "",
        "@[expose] public section",
        "",
        "namespace DepositFv",
    ]
    names = labels(REPO / RUNTIME_SOURCE)
    offsets = jump_destinations(read_hex(REPO / RUNTIME_CODE.hex_file))
    # geas puts one JUMPDEST at each label, in the order of the source.
    if len(names) != len(offsets):
        sys.exit(f"{RUNTIME_SOURCE}: {len(names)} labels but {len(offsets)} jump destinations")
    for name, offset in zip(names, offsets, strict=True):
        out += [
            "",
            f"/-- The offset of the label `{name}` in the {RUNTIME_CODE.what}. -/",
            f"def {camel(name)} : Nat := {offset:#x}",
        ]
    out += ["", "end DepositFv", ""]
    return "\n".join(out)


def blocks_lean() -> str:
    """The text of `Blocks.lean`: each block, with a mask of the bytes that its copies share."""
    code = read_hex(REPO / RUNTIME_CODE.hex_file)
    out = [
        "module",
        "",
        "public import EthLib.Execution.Proofs.Evm.Logic.NatCode",
        "",
        "/-!",
        "# The blocks that the runtime code repeats",
        "",
        "- `tools/generate-code.py` writes this file from `bytecode/`.",
        "- A block has zeros for the bytes that differ between its copies, "
        "and a mask of the others.",
        "- The proofs check each copy against the code, so nothing here is trusted.",
        "-/",
        "",
        "@[expose] public section",
        "",
        "namespace DepositFv",
        "",
        "open EthLib.Execution.Evm.Logic",
    ]
    for block in BLOCKS:
        copies = [code[at : at + block.size] for at in block.copies]
        shared = [len(set(column)) == 1 for column in zip(*copies, strict=True)]
        data = bytes(b if same else 0 for b, same in zip(copies[0], shared, strict=True))
        mask = sum(1 << i for i, same in enumerate(shared) if same)
        out += [
            "",
            f"/-- The size of the block `{block.name}`. -/",
            f"def {block.name}_SIZE : Nat := {block.size}",
            "",
            f"/-- The block `{block.name}` as one number, the first byte highest. -/",
            f"def {block.name}_NUMBER : Nat :=",
            f"  0x{data.hex()}",
            "",
            f"/-- {block.doc} -/",
            f"def {block.name} : ByteArray := NatCode.ofNat {block.name}_NUMBER {block.name}_SIZE",
            "",
            f"/-- The bytes that every copy of the block `{block.name}` shares, "
            "as one bit per byte. -/",
            f"def {block.name}_SHARED : Nat :=",
            f"  {mask:#x}",
        ]
    out += ["", "end DepositFv", ""]
    return "\n".join(out)


def check_registry() -> None:
    """Fail unless the registry of this repository has the bytes that its pinned proof covers."""
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    pinned = {p["rev"] for p in manifest["packages"] if "system-registry" in p["name"]}
    if pinned != {REGISTRY_PROOF}:
        sys.exit(f"the manifest pins the proof of the registry at {pinned}, not {REGISTRY_PROOF}")
    if REGISTRY_PROOF not in (ROOT / "lakefile.lean").read_text():
        sys.exit(f"lakefile.lean does not pin the proof of the registry at {REGISTRY_PROOF}")
    for hex_file, digest in REGISTRY_SHA256.items():
        if hashlib.sha256(read_hex(REPO / hex_file)).hexdigest() != digest:
            sys.exit(f"{hex_file} is not the bytecode that the proof of the registry covers")


def main() -> None:
    """Write the files, or with `--check` fail when they differ from what they should hold."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check the files, and write none")
    args = parser.parse_args()
    check_registry()
    files = {CODE_LEAN: code_lean(), LAYOUT_LEAN: layout_lean(), BLOCKS_LEAN: blocks_lean()}
    stale = [path for path, text in files.items() if not path.exists() or path.read_text() != text]
    if args.check:
        for path in stale:
            name = path.relative_to(REPO)
            print(f"{name} is stale: run tools/generate-code.py", file=sys.stderr)
        sys.exit(1 if stale else 0)
    for path in stale:
        path.write_text(files[path])


if __name__ == "__main__":
    main()
