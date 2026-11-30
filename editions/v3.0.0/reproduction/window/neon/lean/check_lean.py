#!/usr/bin/env python3
"""Verify EarlierWindowProof.lean and LocalSpeedBounds.lean with Lean 4.24 (--trust=0)."""
from __future__ import annotations

import os
import pathlib
import re
import subprocess
import sys

LEAN_DIR = pathlib.Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_COUNTS = {
    "EarlierWindowProof.lean": 11,
    "LocalSpeedBounds.lean": 6,
}


def check_file(lean_bin: str, path: pathlib.Path, expected_thms: int) -> None:
    cmd = [lean_bin, "--trust=0", "-DwarningAsError=true", str(path)]
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        sys.stderr.write(proc.stdout + proc.stderr)
        raise SystemExit(f"Lean check failed on {path.name} (exit {proc.returncode})")
    found = 0
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", proc.stdout):
        thm = m.group(1)
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        bad = axs - ALLOWED_AXIOMS
        assert not bad, f"{path.name}: forbidden axioms on {thm}: {bad}"
        found += 1
    assert found == expected_thms, f"{path.name}: expected {expected_thms} axiom checks, saw {found}"
    print(f"[PASS] {path.name}: {found}/{expected_thms} theorems verified (--trust=0, standard axioms only)")


def main() -> int:
    lean_bin = os.environ.get("LEAN_BIN", "lean")
    for fname, count in EXPECTED_COUNTS.items():
        check_file(lean_bin, LEAN_DIR / fname, count)
    return 0


if __name__ == "__main__":
    sys.exit(main())
