"""Build the archived sources with Lean 4.24.0 and inspect the declared axioms."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = ("CardPProof", "CardPAdd2Proof", "PSweep")
LOCKS = {
    "lean-toolchain": "42779d67b81608af8a12aa4328d2ab47ca201925b3b2bd68369587b5340bb434",
    "lake-manifest.json": "d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8",
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check(lean, mathlib, overlays):
    library = mathlib / ".lake/build/lib/lean"
    if not library.is_dir() or any(sha256((mathlib / file).read_bytes()).hexdigest() != h
                                  for file, h in LOCKS.items()):
        raise ValueError("Expected a built Mathlib checkout at the documented pin")
    lean_version = subprocess.check_output([lean, "--version"], text=True)
    if "version 4.24.0," not in lean_version or "797c613eb9b6d4ec95db23e3e00af9ac6657f24b" not in lean_version:
        raise ValueError(lean_version.strip())
    print(lean_version.strip(), flush=True)
    dependencies = sorted((mathlib / ".lake/packages").glob("*/.lake/build/lib/lean"))
    with tempfile.TemporaryDirectory(prefix="cpl-lean-") as work:
        root = Path(work)
        search = [root, *overlays, library, *dependencies]
        env = os.environ | {"LEAN_PATH": os.pathsep.join(map(str, search)), "LEAN_NUM_THREADS": "1"}
        cmd = [lean, "-j1", "--trust=0", "-DwarningAsError=true"]

        def run(*args):
            return subprocess.run([*cmd, *args], cwd=root, env=env, check=True,
                                  text=True, stdout=subprocess.PIPE).stdout

        probe = [f"import {module}" for module in MODULES]
        expected = set()
        for module in MODULES:
            name = f"{module}.lean"
            source = HERE / "methods" / name
            shutil.copyfile(source, root / name)
            run("-o", f"{module}.olean", name)
            text = source.read_text()
            namespace, = re.findall(r"^namespace ([A-Za-z][A-Za-z0-9_]*)$", text, re.M)
            theorems = re.findall(r"^(?:theorem|lemma) (\S+)", text, re.M)
            print(f"{module}: clean build with {len(theorems)} public declarations.", flush=True)
            for theorem in theorems:
                full = f"{namespace}.{theorem}"
                probe.append(f"#print axioms {full}")
                expected.add(full)
        (root / "Probe.lean").write_text("\n".join(probe) + "\n")
        seen = set()
        for row in run("Probe.lean").splitlines():
            item = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", row)
            if item is None:
                raise ValueError(row)
            name, axioms = item.groups()
            if name in seen or not set(axioms.split(", ") if axioms else []) <= ALLOWED_AXIOMS:
                raise ValueError(row)
            seen.add(name)
        if seen != expected:
            raise ValueError(seen ^ expected)
        print(f"Fresh imports verified allowed axioms for {len(seen)} declarations.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--overlay", type=Path, action="append", default=[])
    args = parser.parse_args()
    lean = shutil.which(args.lean)
    if lean is None:
        parser.error(f"Lean executable {args.lean} is unavailable")
    check(Path(lean).resolve(), args.mathlib.resolve(), [p.resolve() for p in args.overlay])


if __name__ == "__main__":
    main()
