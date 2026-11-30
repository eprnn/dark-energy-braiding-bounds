"""Reaggregate the archived CPL certificate ledgers using exact integer weights."""

import argparse
from fractions import Fraction
import json
from pathlib import Path

import numpy as np

from inputs import DATASETS, HERE, entries, read_rows

RATIOS = ("1/50", "1/25", "1/20", "3/50", "2/25", "1/10")
CLASSES = ("U", "C1")
POPS = ("all", "ph", "cross", "pos")
COUNTS = {"pantheonplus": 100918, "union3": 108724, "desy5": 61168, "no_sn": 85768}
PAIRS = {
    "U_004_to_010": ((1, 0), (5, 0)),
    "C1_to_U_008": ((4, 1), (4, 0)),
    "C1_to_U_010": ((5, 1), (5, 0)),
}
STATUS_FIELDS = ("joint", "primary_sweep", "independent_sweep", "independent_sweep_direct", "p1", "independent_p1")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def tables(dataset):
    with np.load(HERE / "status" / f"{dataset}.npz", allow_pickle=False) as source:
        return {key: source[key] for key in source.files}


def closure(labels):
    excluded = np.maximum.accumulate((labels == 1)[::-1], axis=0)[::-1]
    compatible = np.maximum.accumulate(labels == -1, axis=0)
    excluded[:, 1] |= excluded[:, 0]
    compatible[:, 0] |= compatible[:, 1]
    require(not np.any(excluded & compatible), "Conflicting labels under monotonicity and inclusion")
    return excluded.astype(np.int8) - compatible.astype(np.int8)


def validate(data, name):
    n = COUNTS[name]
    for field in ("chain", "ordinal", "weight", "ph", "cross", "pos", "valid"):
        require(data[field].shape == (n,), f"{name} malformed {field}")
    require(np.issubdtype(data["weight"].dtype, np.integer) and np.all(data["weight"] > 0),
            f"{name} weight dtype or positivity")
    require(np.array_equal(np.unique(data["chain"]), [1, 2, 3, 4]) and
            np.all(data["chain"][1:] >= data["chain"][:-1]), f"{name} invalid chain numbers or sort")
    for i in range(1, 5):
        ordinal = data["ordinal"][data["chain"] == i]
        require(np.array_equal(ordinal, np.arange(1, len(ordinal) + 1)), f"{name} chain {i} ordinal gap")
    for flag in ("ph", "cross", "pos", "valid"):
        require(data[flag].dtype == np.bool_, f"{name} invalid flag {flag}")
    require(not np.any(data["pos"] & data["ph"]) and np.all(~data["cross"] | data["ph"]),
            f"{name} invalid phase relations")
    for field in STATUS_FIELDS:
        expected_shape = (n,) if field in ("p1", "independent_p1") else (6, 2, n)
        label = data[field]
        require(label.shape == expected_shape and label.dtype == np.int8 and
                np.all(np.isin(label, [-1, 0, 1])), f"{name} invalid status field {field}")
        require(np.all(label[..., ~data["valid"]] == 0), f"{name} invalid background has settled status")
    core, other, union = (data[f] for f in ("primary_sweep", "independent_sweep", "joint"))
    require(not np.any(core * other == -1), f"{name} conflicting independent certificates")
    require(np.array_equal(union, np.where(core != 0, core, other)), f"{name} wrong sign union")
    require(np.array_equal(closure(data["independent_sweep_direct"]), other), f"{name} wrong independent closure")
    for state in (core, other, union):
        require(np.array_equal(closure(state), state), f"{name} grid or class closure failed")
    p1, p1_check = (data[field] for field in ("p1", "independent_p1"))
    require(np.all((p1_check == 0) | (p1_check == p1)), f"{name} independent P1 subset failed")
    require(np.all(union[:, :, data["pos"] & data["valid"]] == -1), f"{name} positive endpoint control failed")


def verify_input_rows(directory, name, data):
    for entry in entries():
        if entry["dataset"] != name:
            continue
        chain = entry["chain"]
        expected = np.flatnonzero(data["chain"] == chain)
        seen = 0
        for idx, row in zip(expected, read_rows(directory, entry), strict=True):
            weight, obc, ode, w0, wa = row
            one = 1 + w0
            other = 3 * one + 2 * wa
            flags = (one < 0 or other < 0, one * other < 0, one > 0 and other > 0, ode > 0 and 1-obc-ode >= 0)
            require(weight == data["weight"][idx], f"{name} chain {chain} weight mismatch")
            require(flags == tuple(bool(data[field][idx]) for field in ("ph", "cross", "pos", "valid")),
                    f"{name} chain {chain} phase or background mismatch")
            seen += 1
        require(seen == len(expected), f"{name} chain {chain} row count mismatch")


def percent(numerator, denominator, upper=False):
    units = (1_000_000 * numerator + (denominator - 1 if upper else 0)) // denominator
    whole, frac = divmod(units, 10_000)
    return f"{whole}.{frac:04d}"


def sumw(weight, mask):
    return int(weight[mask].sum(dtype=np.int64))


def count(weight, selected, label):
    total = sumw(weight, selected)
    excluded = sumw(weight, selected & (label == 1))
    compatible = sumw(weight, selected & (label == -1))
    return dict(rows=int(np.count_nonzero(selected)), W=total, E=excluded, C=compatible,
                unresolved=total - excluded - compatible,
                fraction=[str(Fraction(excluded, total)), str(Fraction(total-compatible, total))] if total else None,
                percent_outward=[percent(excluded, total), percent(total-compatible, total, True)] if total else None)


def paired(weight, selected, tighter, looser):
    # Every certain switch is both excluded in the stricter setting and compatible in the looser one.
    # A possible switch cannot be already compatible in the stricter setting or already excluded in the looser one.
    W = sumw(weight, selected)
    certain = sumw(weight, selected & (tighter == 1) & (looser == -1))
    possible = sumw(weight, selected & (tighter != -1) & (looser != 1))
    return dict(W=W, certain=certain, possible=possible)


def accumulate(data):
    weight = data["weight"]
    groups = {"pooled": np.ones(len(weight), dtype=bool)}
    groups.update({str(i): data["chain"] == i for i in range(1, 5)})
    masks = {"all": groups["pooled"], **{key: data[key] for key in POPS[1:]}}
    outputs = {"p1": {}, "sweep": {}, "paired": {}}
    for trim in (0, 30):
        selected = np.zeros(len(weight), dtype=bool)
        for i in range(1, 5):
            chain = groups[str(i)]
            drop = int(chain.sum()) * trim // 100
            selected |= chain & (data["ordinal"] > drop)
        name = f"T{trim}"
        outputs["p1"][name] = {}
        outputs["sweep"][name] = {}
        for group, mask in groups.items():
            use = {pop: selected & mask & eligible for pop, eligible in masks.items()}
            outputs["p1"][name][group] = {pop: count(weight, use[pop], data["p1"]) for pop in POPS}
            outputs["sweep"][name][group] = {
                cls: {ratio: {pop: count(weight, use[pop], data["joint"][r, c]) for pop in POPS}
                      for r, ratio in enumerate(RATIOS)}
                for c, cls in enumerate(CLASSES)
            }
        outputs["paired"][name] = {
            pop: {key: paired(weight, selected & masks[pop], data["joint"][A], data["joint"][B])
                  for key, (A, B) in PAIRS.items()}
            for pop in ("ph", "cross")
        }
    return outputs


def report(results):
    def cells(cls, ratio):
        return [record["sweep"][trim]["pooled"][cls][ratio]["ph"] for record in results.values()
                for trim in ("T0", "T30")]

    baseline = [result["p1"][trim]["pooled"]["ph"] for result in results.values()
                for trim in ("T0", "T30")]
    require(min(Fraction(row["E"], row["W"]) for row in baseline) > Fraction(993, 1000), "Baseline exclusion")
    crossings = [result["p1"]["T0"]["pooled"]["cross"]["C"] for result in results.values()]
    require(crossings == [1637, 372, 265, 106], "Baseline compatible-crossing weight")
    print(f"Baseline T0 compatible literal-crossing weights, in dataset order: {crossings}")
    print("Dataset       trim  P1 U .04 (%)       Sweep U .04 (%)    U .06 (%)          U .08 (%)          U .10 (%)          C1 .10 (%)")
    headline = (("U", "1/25"), ("U", "3/50"), ("U", "2/25"), ("U", "1/10"), ("C1", "1/10"))
    for name, result in results.items():
        for trim, groups in result["sweep"].items():
            row = [result["p1"][trim]["pooled"]["ph"], *(groups["pooled"][c][r]["ph"] for c, r in headline)]
            shown = ["–".join(cell["percent_outward"]) for cell in row]
            print(f"{name:13} {trim:4}  " + "  ".join(f"{value:17}" for value in shown))
    tests = [("U .06 excluded", "U", "3/50", "E"),
             ("U .08 compatible", "U", "2/25", "C"),
             ("U .08 excluded", "U", "2/25", "E"),
             ("C1 .10 excluded", "C1", "1/10", "E")]
    for label, cls, ratio, field in tests:
        minimum = min(Fraction(x[field], x["W"]) for x in cells(cls, ratio))
        if label != "U .08 excluded":
            require(minimum > Fraction(1, 2), f"Missing majority: {label}")
        print(f"Minimum {label}: {percent(minimum.numerator, minimum.denominator)}%")
    u10 = cells("U", "1/10")
    require(sum(x["E"] for x in u10) == 0 and sum(x["unresolved"] > 0 for x in u10) == 1, "U .10 endpoint")
    tail = results["desy5"]["sweep"]["T0"]["pooled"]["U"]["1/10"]["ph"]
    require((tail["W"], tail["unresolved"]) == (170346, 4), "U .10 remaining tail")
    print("U .10: all phantom weight certified compatible in seven selections; DES Y5 T0 leaves 4 of 170346 unresolved.")
    for key in PAIRS:
        for pop in ("ph", "cross"):
            rows = [record["paired"][trim][pop][key] for record in results.values() for trim in ("T0", "T30")]
            minimum = min(Fraction(row["certain"], row["W"]) for row in rows)
            print(f"Minimum certified paired switch {key} ({pop}): {percent(minimum.numerator, minimum.denominator)}%")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--chains", type=Path, help="also verify weights and phase flags from hash-pinned input chains")
    parser.add_argument("--json-out", type=Path, help="write all pooled and chainwise counts and exact brackets")
    args = parser.parse_args()
    results = {}
    seen = 0
    for name in DATASETS:
        data = tables(name)
        validate(data, name)
        if args.chains:
            verify_input_rows(args.chains, name, data)
        results[name] = accumulate(data)
        seen += len(data["chain"])
    require(seen == 356_578, "Physical row count")
    cells = seen * len(RATIOS) * len(CLASSES)
    require(cells == 4_278_936, "Row-grid cell count")
    print(f"{seen:,} physical rows, {cells:,} unique row-grid cells, zero opposite-label overlaps.")
    report(results)
    if args.json_out:
        args.json_out.write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()
