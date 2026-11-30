"""Rerun the independently implemented Arb proof methods on the official chains."""

import argparse
from pathlib import Path
import sys
import tempfile
import types

from flint import arb
import numpy as np

from inputs import DATASETS, HERE, entries, read_rows
from verify import require, tables

IDS = dict(zip(("D_PP", "D_U3", "D_Y5", "D_noSN"), DATASETS, strict=True))
SCALE = 10**9


def exact_ball(lo, hi):
    return (arb(int(lo)) / SCALE).union(arb(int(hi)) / SCALE)


def strict_box(data, indexes, mode):
    require(mode == "eband", "This replay uses the residual-band background")
    coordinates = data["coords"][indexes]
    low, high = coordinates.min(axis=0), coordinates.max(axis=0) + 1
    sums = coordinates[:, :2].sum(axis=1)
    residual_lo = SCALE - int(sums.max()) - 2
    residual_hi = SCALE - int(sums.min())
    require(low[0] >= 0 and low[1] > 0 and residual_lo >= 0, "Invalid coordinate envelope")
    return (exact_ball(low[2], high[2]), exact_ball(low[3], high[3]),
            exact_ball(low[1], high[1]), exact_ball(residual_lo, residual_hi))


def baseline_source():
    path = HERE / "methods" / "p1_interval.py"
    text = path.read_text()
    start = text.index("    def make_box_arb(")
    stop = text.index("\n    heap = []", start)
    text = text[:start] + "    def make_box_arb(idxs):\n        return strict_box(data, idxs, mode)\n" + text[stop:]
    # The lower bound of a concave wing is the min of the outward lower endpoints.
    old = "min(x_lo * (c_lo - x_lo / 2), x_hi * (c_lo - x_hi / 2)) + D_lo"
    new = "arb(min((x_lo * (c_lo - x_lo / 2)).lower(), (x_hi * (c_lo - x_hi / 2)).lower())) + D_lo"
    require(text.count(old) == 2, "Unexpected baseline source body")
    text = text.replace(old, new)
    module = types.ModuleType("p1_strict")
    module.__dict__.update(strict_box=strict_box, __file__=str(path))
    exec(compile(text, str(path), "exec"), module.__dict__)
    return module


def hull_row(row):
    # Floor produces an exact rational lower bound. Add one tick for the upper bound.
    return tuple(int((value * SCALE) // 1) for value in row)


def baseline(directory):
    module = baseline_source()
    for dataset in DATASETS:
        expected = tables(dataset)
        raw = tuple(row for entry in entries() if entry["dataset"] == dataset
                    for row in read_rows(directory, entry))
        require(len(raw) == len(expected["chain"]), f"{dataset} row count")
        weights = np.array([row[0] for row in raw], dtype=np.int64)
        coordinates = np.array([hull_row(row[1:]) for row in raw], dtype=np.int64)
        signs = [(1 + row[3], 3 + 3 * row[3] + 2 * row[4]) for row in raw]
        ph = np.array([min(sign) < 0 for sign in signs])
        pos = np.array([min(sign) > 0 for sign in signs])
        invalid = np.array([row[2] <= 0 or 1 - row[1] - row[2] < 0 for row in raw])
        for field, array in (("weight", weights), ("ph", ph), ("pos", pos), ("valid", ~invalid)):
            require(np.array_equal(expected[field], array), f"{dataset} baseline {field}")
        mid = (coordinates + 0.5) / SCALE
        solver_input = {"coords": coordinates, "w": weights, "w0": mid[:, 2], "wa": mid[:, 3],
                        "ode": mid[:, 1], "u0": 1 - mid[:, 1] - mid[:, 0],
                        "is_dpos": pos, "is_ph": ph, "u0_neg": invalid}
        status, stats = module.classify_dataset_boxes(solver_input)
        require(np.array_equal(status, expected["independent_p1"]), f"{dataset} baseline independent status")
        print(f"{dataset}: reproduced every independent baseline sign from {len(raw)} official rows "
              f"using {stats['boxes_eval']} box evaluations.", flush=True)


def sweep(directory, destination):
    from methods import sweep_interval as native

    native.DATASETS = {source: (str(directory / IDS[source]), files)
                       for source, (_, files) in native.DATASETS.items()}
    original_load = native.verify_and_load_all_datasets
    original_certify = native.certify_subset_kdtree
    original_summary = native.summarize_dataset_trim
    dataset_names = {}
    direct = valid = None
    visited = set()
    verified = set()

    def load():
        data, digests = original_load()
        dataset_names.update({id(chains): IDS[name] for name, chains in data.items()})
        return data, digests

    def certify(pa, undecided, cls, ratio, *args, **kwargs):
        nonlocal direct, valid
        if direct is None:
            valid = pa.valid.copy()
            direct = np.zeros((len(valid), 2, len(native.R_LABELS)), dtype=np.int8)
        c, r = ("U", "C1").index(cls), native.R_LABELS.index(ratio)
        require((c, r) not in visited, "Repeated classification stage")
        visited.add((c, r))
        ex, co, stats = original_certify(pa, undecided, cls, ratio, *args, **kwargs)
        for ids, label in ((ex, 1), (co, -1)):
            index = np.asarray(ids, dtype=np.int64)
            require(len(index) == len(set(ids)), "Duplicate direct UID")
            require(np.all(valid[index]) and np.all(np.isin(index, undecided)), "Invalid or out-of-stage UID")
            require(np.all(direct[index, c, r] == 0), "Contradictory direct UID")
            direct[index, c, r] = label
        return ex, co, stats

    def summarize(chains, state, trim):
        if trim == 0.0:
            name = dataset_names[id(chains)]
            expected = tables(name)
            require(len(visited) == 12, "Missing grid cells")
            rows = [row for chain in chains for row in chain]
            uid = np.array([row["uid"] for row in rows], dtype=np.int64)
            require(np.array_equal(expected["weight"], [row["w_int"] for row in rows]), f"{name} weights")
            trial = direct[uid].copy()
            pos = np.array([row["is_pos"] for row in rows])
            trial[pos & valid[uid], :, :] = -1
            require(np.array_equal(trial.transpose(2, 1, 0), expected["independent_sweep_direct"]),
                    f"{name} direct signs")
            require(np.array_equal(state[uid].transpose(2, 1, 0), expected["independent_sweep"]),
                    f"{name} closed signs")
            verified.add(name)
            print(f"{name}: reproduced every direct and closed sign on all 12 tested cells.", flush=True)
        return original_summary(chains, state, trim)

    native.verify_and_load_all_datasets = load
    native.certify_subset_kdtree = certify
    native.summarize_dataset_trim = summarize
    sys.argv = [str(HERE / "methods" / "sweep_interval.py"), str(destination)]
    native.main()
    require(verified == set(DATASETS), "Missing dataset replay")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("study", choices=("baseline", "sweep"))
    parser.add_argument("chains", type=Path)
    parser.add_argument("--output", type=Path, help="empty directory to retain the sweep aggregate JSON")
    args = parser.parse_args()
    directory = args.chains.resolve(strict=True)
    if args.study == "baseline":
        baseline(directory)
    elif args.output:
        args.output.mkdir(parents=True, exist_ok=False)
        sweep(directory, args.output.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="cpl-sweep-") as work:
            sweep(directory, Path(work))


if __name__ == "__main__":
    main()
