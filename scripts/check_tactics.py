#!/usr/bin/env python3
"""Check tactic spellings in formalizations and the transfer examples.

Run with no arguments to check the repository or pass individual Lean files.
This is a source convention check. Lean tests cover judgment selection and the
lower-level tactics that are intentionally still available to the framework.
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PROOFS = ("GaudisCrypt/Examples", "GaudisCrypt/Lib", ".agents/skills/ec-transfer")
REPLACEMENTS = {
    "ec_auto": "hoare_auto, phoare_auto or equiv_auto",
    "ec_skip": "hoare_skip, phoare_skip or equiv_skip",
    "equiv_skip_ec": "equiv_skip",
    "hoare_inline": "stmt_inline",
    "phoare_inline": "stmt_inline",
    "hoare_wp": "stmt_wp",
    "phoare_wp": "stmt_wp",
    "equiv_if": "stmt_if (guard first) or stmt_if! (routine guard)",
    "auto_prep": "ec_prep",
    "auto_progress": "ec_progress",
    "auto_close": "ec_close",
}

# Lean block comments nest, including inside module and declaration docs.
BLOCK = re.compile(r"/-|-/")
CODE = re.compile(r'/-|--[^\n]*|"(?:[^"\\]|\\.)*"|\b(?:' + "|".join(REPLACEMENTS) + r")\b")


def violations(source):
    depth = pos = 0
    while match := (BLOCK if depth else CODE).search(source, pos):
        token = match[0]
        if token == "/-":
            depth += 1
        elif token == "-/":
            depth -= 1
        elif token in REPLACEMENTS:
            yield source.count("\n", 0, match.start()) + 1, token
        pos = match.end()


def main(paths):
    failed = False
    for path in paths:
        for line, name in violations(path.read_text(encoding="utf-8")):
            print(f"{path}:{line}: replace {name} with {REPLACEMENTS[name]}")
            failed = True
    return int(failed)


if __name__ == "__main__":
    files = [Path(arg) for arg in sys.argv[1:]]
    if not files:
        files = sorted(p for directory in PROOFS for p in (ROOT / directory).rglob("*.lean"))
    sys.exit(main(files))
