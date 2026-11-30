"""Download and check the official input chains, and parse the pinned decimal columns."""

import argparse
from decimal import Decimal, InvalidOperation
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
DATASETS = ("pantheonplus", "union3", "desy5", "no_sn")
COLUMNS = ("weight", "ombh2", "omch2", "H0", "omegam", "omegal", "w", "wa")


def entries():
    return json.loads((HERE / "inputs.json").read_text())["files"]


def chain_path(directory, entry):
    return directory / entry["dataset"] / f"chain.{entry['chain']}.txt"


def verify_bytes(raw, entry):
    if len(raw) != entry["bytes"] or sha256(raw).hexdigest() != entry["sha256"]:
        raise ValueError(f"Official input size or SHA-256 mismatch for {entry['dataset']} chain {entry['chain']}")


def read_rows(directory, entry):
    """Yield exact weight, Omega_bc, Omega_de, w0, wa in physical row order."""
    raw = chain_path(directory, entry).read_bytes()
    verify_bytes(raw, entry)
    width = indexes = None
    for number, line in enumerate(raw.decode("ascii").splitlines(), 1):
        line = line.strip()
        if not line:
            continue
        if line.startswith("#"):
            fields = line.lstrip("#").split()
            if indexes is None and all(name in fields for name in COLUMNS):
                if len(set(fields)) != len(fields):
                    raise ValueError(f"Duplicate header column at line {number}")
                width = len(fields)
                indexes = [fields.index(name) for name in COLUMNS]
            continue
        fields = line.split()
        if indexes is None or len(fields) != width:
            raise ValueError(f"Missing header or malformed width at line {number}")
        try:
            decimal = [Decimal(fields[index]) for index in indexes]
            wgt, ob, oc, H0, _, ode, w0, wa = map(Fraction, decimal)
        except (InvalidOperation, ValueError, OverflowError) as issue:
            raise ValueError(f"Invalid decimal at line {number}") from issue
        if wgt <= 0 or wgt.denominator != 1 or H0 <= 0:
            raise ValueError(f"Invalid weight or H0 at line {number}")
        yield int(wgt), (ob + oc) / (H0 / 100) ** 2, ode, w0, wa
    if indexes is None:
        raise ValueError("Missing chain header")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--download", action="store_true")
    args = parser.parse_args()
    for entry in entries():
        path = chain_path(args.directory, entry)
        if not path.exists() and args.download:
            print(f"Downloading {entry['dataset']} chain {entry['chain']}", flush=True)
            with urlopen(entry["download"], timeout=60) as response:
                raw = response.read(entry["bytes"] + 1)
            verify_bytes(raw, entry)
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("xb") as handle:
                handle.write(raw)
        verify_bytes(path.read_bytes(), entry)
        print(f"{entry['dataset']} chain {entry['chain']} verified")


if __name__ == "__main__":
    main()
