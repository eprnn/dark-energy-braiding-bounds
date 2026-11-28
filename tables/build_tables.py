#!/usr/bin/env python3
"""Replay the released evidence and build the editorial Table 1 and TSV."""

import argparse
import csv
import hashlib
import io
import json
import os
import subprocess
import sys
from fractions import Fraction
from pathlib import Path, PurePosixPath
from tempfile import TemporaryDirectory
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
PINS = {
    "cpl": "91801cd194a5bf350f5515311c43bc1588235f0977386f9d35de2a304813f750",
    "q": "157991f8ed297d8b4e656ba0b2b6a01ca7283e3bb95d491c3f43ea5d690f9081",
}
SELECTIONS = ("pantheonplus", "union3", "desy5", "no_sn")
TRIMS = ("T0", "T30")
FLEX = ("bao", "bao_pantheonplus", "bao_desy5")
FAMILIES = ("flat_cpl", "smooth_bin", "flexknot")
CLASSES = ("U", "C1")
RATIOS = ("0.02", "0.04", "0.05", "0.06", "0.08", "0.10")
COMMON = (
    ("U", "0.04"), ("U", "0.06"), ("U", "0.08"),
    ("C1", "0.04"), ("C1", "0.08"), ("C1", "0.10"),
)
POPULATIONS = ("phantom", "all")


class Row(NamedTuple):
    family: str
    selection: str
    trim: str
    knots: int | None
    method: str
    amplitude_class: str
    cap: str
    population: str
    population_rows: int | None
    integer_weight: int | None
    lower_fraction: Fraction
    upper_fraction: Fraction


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def verify(reproduction):
    for study, expected in PINS.items():
        folder = reproduction / study
        manifest = folder / "SHA256SUMS"
        if sha(manifest) != expected:
            raise ValueError(f"Released {study} manifest differs from its pin")
        for line in manifest.read_text(encoding="utf-8").splitlines():
            digest, name = line.split("  ", 1)
            relative = PurePosixPath(name)
            if relative.is_absolute() or ".." in relative.parts or sha(folder / relative) != digest:
                raise ValueError(f"Released {study} input does not match {name}")


def replay(repo, work):
    reproduction = repo / "reproduction"
    verify(reproduction)
    counts = work / "cpl-counts.json"
    env = dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1")
    subprocess.run(
        [sys.executable, "-B", "-W", "error", "verify.py", "--json-out", str(counts)],
        cwd=reproduction / "cpl", env=env, check=True,
    )
    replay_q = subprocess.check_output(
        [sys.executable, "-B", "-W", "error", "replay.py"],
        cwd=reproduction / "q", env=env,
    )
    archived_q = (reproduction / "q/data/replayed-results.json").read_bytes()
    if replay_q != archived_q:
        raise ValueError("Released non-CPL accounting did not replay byte-for-byte")
    return json.loads(counts.read_bytes()), json.loads(replay_q)


def interval(values):
    lower, upper = map(Fraction, values)
    if not 0 <= lower <= upper <= 1:
        raise ValueError(f"Invalid exclusion bracket {values}")
    return lower, upper


def cpl_row(selection, trim, method, amp, cap, population, cell):
    w, e, c = (cell[key] for key in ("W", "E", "C"))
    bounds = interval(cell["fraction"])
    if not w > 0 or w - e - c != cell["unresolved"] or bounds != (Fraction(e, w), 1 - Fraction(c, w)):
        raise ValueError("CPL count arithmetic differs from its archived bracket")
    return Row("flat_cpl", selection, trim, None, method, amp, cap, population, cell["rows"], w, *bounds)


def rows_from(cpl, q):
    for selection in SELECTIONS:
        for trim in TRIMS:
            cohort = cpl[selection]
            smooth = q["arm_a"][selection][trim]
            smooth_total = smooth["total_weight"]
            incidence_lo, incidence_hi = interval(smooth["phase_incidence"]["ph"])
            smooth_phantom = incidence_lo * smooth_total
            if incidence_lo != incidence_hi or smooth_phantom.denominator != 1:
                raise ValueError(f"Expected definitive integer phantom weight for {selection}/{trim}")
            for pop in POPULATIONS:
                key = "ph" if pop == "phantom" else "all"
                sweep = cohort["sweep"][trim]["pooled"]
                for amp in CLASSES:
                    for cap in RATIOS:
                        cell = sweep[amp][str(Fraction(cap))][key]
                        yield cpl_row(selection, trim, "common_profile_sweep", amp, cap, pop, cell)
                baseline = cohort["p1"][trim]["pooled"][key]
                yield cpl_row(selection, trim, "per_background_baseline", "U", "0.04", pop, baseline)
                for amp, cap in COMMON:
                    cell = smooth["grid"][f"{amp}_{cap}"][key]
                    lo, hi = interval(cell["marginal_intersection"])
                    if pop == "phantom":
                        p_lo, p_hi = interval(sweep[amp][str(Fraction(cap))][key]["fraction"])
                        if tuple(map(Fraction, cell["difference_from_matched_cpl"])) != (lo - p_hi, hi - p_lo):
                            raise ValueError(f"Matched CPL reference differs for {selection}/{trim}/{amp}/{cap}")
                    population_rows = sum(smooth["retained_rows_by_chain"]) if pop == "all" else None
                    weight = smooth_total if pop == "all" else int(smooth_phantom)
                    yield Row("smooth_bin", selection, trim, None, "marginal_intersection",
                              amp, cap, pop, population_rows, weight, lo, hi)

    for selection in FLEX:
        for knots in (2, 3):
            cohort = q["arm_b"][f"{selection}_n{knots}"]
            for amp, cap in COMMON:
                grid_key = f"{amp}_{cap}"
                for pop in POPULATIONS:
                    key = "ph" if pop == "phantom" else "all"
                    bounds = interval(cohort["grid"][grid_key][key])
                    n = sum(cohort["joint_counts_excluded_compatible_unresolved"][grid_key][key])
                    if n <= 0 or n > cohort["rows"] or (pop == "all" and n != cohort["rows"]):
                        raise ValueError(f"Flexknot population count differs for {selection}/N={knots}")
                    yield Row("flexknot", selection, "", knots, "nominal_row_union",
                              amp, cap, pop, n, None, *bounds)


def tsv(rows):
    out = io.StringIO(newline="")
    writer = csv.writer(out, delimiter="\t", lineterminator="\n")
    writer.writerow(Row._fields)
    writer.writerows(rows)
    return out.getvalue()


def percent(value, upper=False):
    units = value * 10_000
    whole = -(-units.numerator // units.denominator) if upper else units.numerator // units.denominator
    return f"{whole // 100}.{whole % 100:02d}"


def envelope(rows, family, amp, cap):
    entries = [
        row for row in rows
        if row.family == family and row.amplitude_class == amp and row.cap == cap
        and row.population == "phantom" and row.method != "per_background_baseline"
    ]
    expected = 8 if family != "flexknot" else 6
    if not entries:
        if family == "flat_cpl" or (amp, cap) in COMMON:
            raise ValueError(f"Missing reported grid cell {family}/{amp}/{cap}")
        return r"\textemdash"
    if len(entries) != expected or (family != "flat_cpl" and (amp, cap) not in COMMON):
        raise ValueError(f"Unexpected grid coverage for {family}/{amp}/{cap}")
    lo = min(row.lower_fraction for row in entries)
    hi = max(row.upper_fraction for row in entries)
    return rf"$[{percent(lo)},\,{percent(hi, upper=True)}]$"


def latex(rows):
    body = []
    for amp in CLASSES:
        if body:
            body.append(r"\addlinespace[0.35em]")
        for i, cap in enumerate(RATIOS):
            cells = [amp if i == 0 else "", cap, *(envelope(rows, family, amp, cap) for family in FAMILIES)]
            body.append(" & ".join(cells) + r" \\")
    return r"""\begin{table}[!tbp]
\centering
\caption{Certified exclusion brackets among phantom-bearing histories.}
\label{tab:certified-grid}
\small
\begin{tabular}{@{}llccc@{}}
\toprule
Class & Cap \(R\) & Flat CPL (\%) & Smooth bins (\%) & Flexknot (\%) \\
\midrule
""" + "\n".join(body) + r"""
\bottomrule
\end{tabular}
\par\smallskip
\begin{minipage}{\linewidth}
Phantom means \(w<-1\) somewhere on \(0\le z\le2\). For each cohort, the
lower bound is the certified excluded weight divided by the phantom weight,
and the upper bound is one minus the corresponding compatible fraction.
Each interval runs from the smallest lower bound to the largest upper bound
across separate cohorts, rounded outward. Interval widths reflect unresolved
certification within a cohort and differences between cohorts. Sampling
uncertainty is a separate quantity. CPL and smooth bins
use four DESI DR2 BAO+CMB likelihood selections at each of two trims.
Flexknot uses six no-CMB likelihood and fixed-knot combinations.
Class U requires \(b<2\), class C1 also requires \(|b|\le1\), and both require
\(q>0\) and \(|b|\le Rq\) on the window. Dashes mark untested settings.
The supplement gives exact endpoints for phantom and all retained weights.
\end{minipage}
\end{table}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="local copy of the released reproduction repository")
    parser.add_argument("--out", type=Path, help="write both outputs in this directory instead of the distribution layout")
    parser.add_argument("--check", action="store_true", help="compare with the bundled outputs")
    args = parser.parse_args()
    out = args.out.resolve() if args.out else None
    with TemporaryDirectory(prefix="editorial-tables-") as work:
        rows = list(rows_from(*replay(args.repo.resolve(), Path(work).resolve())))
    if len(rows) != 376 or len({row[:8] for row in rows}) != len(rows):
        raise ValueError("Unexpected number of unique per-selection cells")
    outputs = {"table1.tex": latex(rows), "exclusion_by_selection.tsv": tsv(rows)}
    if out is not None and not args.check:
        out.mkdir(parents=True, exist_ok=True)
    for name, contents in outputs.items():
        directory = out if out is not None else (HERE.parent if name == "table1.tex" else HERE)
        path = directory / name
        if args.check:
            if path.read_bytes() != contents.encode("utf-8"):
                raise ValueError(f"{name} differs from the released-evidence replay")
        else:
            path.write_bytes(contents.encode("utf-8"))
        print(f"{path.name} {'matches' if args.check else 'generated'}")
    print(f"{len(rows)} separate bracket records from the released evidence")


if __name__ == "__main__":
    main()
