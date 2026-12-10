#!/usr/bin/env python3
"""Auxiliary static hygiene checker for repository-owned Lean 4 source files.

Checks repository Lean sources (excluding `.lake/` and external dependencies) for:
  1. Forbidden proof/trust escapes in code (after stripping comments and string literals):
     - `sorry`
     - `admit`
     - `axiom` declarations
     - `native_decide`
  2. Host-specific absolute paths in raw source (including comments and strings):
     - `/Users/`, `/home/`, Windows `C:\\Users\\`

Note: This script is an auxiliary check. Lean's own kernel axiom audit via
`scripts/Axioms.lean` and `scripts/AxiomsM5.lean` is the authoritative check
for axiom dependencies.
"""

from __future__ import annotations

import argparse
import pathlib
import re
import sys
from typing import Iterable, List, Tuple

CODE_RULES: List[Tuple[str, re.Pattern[str]]] = [
    ("forbidden-sorry", re.compile(r"\bsorry\b")),
    ("forbidden-admit", re.compile(r"\badmit\b")),
    ("forbidden-native-decide", re.compile(r"\bnative_decide\b")),
    ("forbidden-custom-axiom", re.compile(r"(?:^|[;\s])axiom\b")),
]

RAW_PATH_RULES: List[Tuple[str, re.Pattern[str]]] = [
    ("local-abs-path-macos", re.compile(r"/Users/")),
    ("local-abs-path-linux", re.compile(r"/home/")),
    ("local-abs-path-windows", re.compile(r"[A-Za-z]:\\Users\\")),
]


def strip_lean_comments_and_strings(source: str) -> str:
    """Replace Lean comments (`-- ...`, nested `/- ... -/`) and string literals
    with spaces while preserving newline positions for accurate line numbers."""
    out: List[str] = []
    n = len(source)
    i = 0
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.extend([" ", " "])
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.extend([" ", " "])
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append(" ")
                out.append("\n" if nxt == "\n" else " ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        # Normal code state
        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.extend([" ", " "])
            i += 2
        elif ch == "/" and nxt == "-":
            block_depth = 1
            out.extend([" ", " "])
            i += 2
        elif ch == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def default_lean_files(repo_root: pathlib.Path) -> List[pathlib.Path]:
    files: List[pathlib.Path] = []
    root_lib = repo_root / "TammesContactGraphs.lean"
    if root_lib.is_file():
        files.append(root_lib)
    lib_dir = repo_root / "TammesContactGraphs"
    if lib_dir.is_dir():
        files.extend(sorted(lib_dir.rglob("*.lean")))
    scripts_dir = repo_root / "scripts"
    if scripts_dir.is_dir():
        files.extend(sorted(scripts_dir.glob("Axioms*.lean")))
    return files


def check_file(path: pathlib.Path) -> List[Tuple[int, str, str]]:
    raw = path.read_text(encoding="utf-8")
    stripped = strip_lean_comments_and_strings(raw)
    violations: List[Tuple[int, str, str]] = []

    raw_lines = raw.splitlines()
    stripped_lines = stripped.splitlines()

    for lineno, line in enumerate(stripped_lines, start=1):
        for rule_name, pattern in CODE_RULES:
            if pattern.search(line):
                snippet = raw_lines[lineno - 1].strip() if lineno - 1 < len(raw_lines) else line.strip()
                violations.append((lineno, rule_name, snippet))

    for lineno, line in enumerate(raw_lines, start=1):
        for rule_name, pattern in RAW_PATH_RULES:
            if pattern.search(line):
                violations.append((lineno, rule_name, line.strip()))

    return violations


def run_checks(files: Iterable[pathlib.Path], display_root: pathlib.Path | None = None) -> int:
    file_list = list(files)
    if not file_list:
        print("ERROR: No Lean files found to check.", file=sys.stderr)
        return 2

    total_violations = 0
    for path in file_list:
        rel = path
        if display_root is not None:
            try:
                rel = path.relative_to(display_root)
            except ValueError:
                rel = path
        violations = check_file(path)
        for lineno, rule_name, snippet in violations:
            total_violations += 1
            print(f"HYGIENE_FAIL: {rel}:{lineno}: [{rule_name}] {snippet}", file=sys.stderr)

    if total_violations > 0:
        print(
            f"Lean hygiene check FAILED: {total_violations} violation(s) across {len(file_list)} file(s).",
            file=sys.stderr,
        )
        return 1

    print(f"Lean hygiene check PASSED: 0 violations across {len(file_list)} repository Lean file(s).")
    return 0


def main(argv: List[str]) -> int:
    parser = argparse.ArgumentParser(description="Check repository Lean sources for hygiene violations.")
    parser.add_argument(
        "--root",
        type=pathlib.Path,
        default=pathlib.Path("."),
        help="Repository root directory (default: current directory).",
    )
    parser.add_argument(
        "files",
        nargs="*",
        type=pathlib.Path,
        help="Optional explicit Lean files to check (overrides default repository scan).",
    )
    args = parser.parse_args(argv)

    root = args.root.resolve()
    if args.files:
        targets = [p.resolve() for p in args.files]
        return run_checks(targets, display_root=root)

    targets = default_lean_files(root)
    return run_checks(targets, display_root=root)


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
