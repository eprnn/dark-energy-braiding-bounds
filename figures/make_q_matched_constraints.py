#!/usr/bin/env python3
"""Render the two-panel paper figure from the adjacent TSV."""

import argparse
import csv
import os
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
STEM = "q_matched_constraints"
TSV = HERE / f"{STEM}.tsv"
SETTINGS = (
    ("U", "0.04"), ("U", "0.06"), ("U", "0.08"),
    ("C1", "0.04"), ("C1", "0.08"), ("C1", "0.10"),
)
LIKELIHOODS = (
    ("BAO", "desidr2", "BAO only"),
    ("BAO+PP", "desidr2_pantheonplus", "BAO + Pantheon+"),
    ("BAO+Y5", "desidr2_des5y", "BAO + DESY5"),
)
COLUMNS = (
    "panel", "quantity", "sample", "model", "amplitude_class", "R",
    "knots", "lower_fraction", "upper_fraction", "source",
)


def interval(data):
    lower, upper = map(Fraction, data)
    if not 0 <= lower <= upper <= 1:
        raise ValueError(f"Invalid weight fraction interval {data}")
    return lower, upper


def read_plot_data():
    with TSV.open(newline="", encoding="utf-8") as stream:
        reader = csv.DictReader(stream, delimiter="\t")
        if tuple(reader.fieldnames or ()) != COLUMNS:
            raise ValueError("Unexpected TSV header")
        lookup = {}
        for row in reader:
            key = tuple(row[field] for field in COLUMNS[:7])
            if key in lookup:
                raise ValueError(f"Duplicate TSV data {key}")
            bounds = interval((row["lower_fraction"], row["upper_fraction"]))
            lookup[key] = tuple(float(value * 100) for value in bounds)
    if len(lookup) != 20:
        raise ValueError("Expected 12 exclusion intervals, 6 posterior intervals and 2 priors")
    return lookup


def render(values, cache, output_dir):
    os.environ["MPLCONFIGDIR"] = cache
    import matplotlib as mpl

    mpl.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.lines import Line2D
    from matplotlib.ticker import FixedLocator, FormatStrFormatter

    blue, rust = "#245987", "#AD4824"
    dark, light = "#24292E", "#DEDFDE"
    plt.rcdefaults()
    plt.rcParams.update({
        "font.family": "DejaVu Sans", "font.size": 8,
        "mathtext.fontset": "dejavusans", "text.color": dark,
        "axes.labelcolor": dark, "axes.edgecolor": dark,
        "xtick.color": dark, "ytick.color": dark,
        "axes.linewidth": 0.65, "pdf.fonttype": 42,
    })

    fig, (left, right) = plt.subplots(
        1, 2, figsize=(7.25, 3.45), gridspec_kw={"width_ratios": [1.13, 1]},
    )
    fig.subplots_adjust(left=.107, right=.978, bottom=.15, top=.752, wspace=.54)

    def setup(axis, xrange, ticks, xlabel, letter, title):
        axis.set_xlim(*xrange)
        axis.xaxis.set_major_locator(FixedLocator(ticks))
        axis.xaxis.set_major_formatter(FormatStrFormatter("%d"))
        axis.set_ylim(-.62, 5.62)
        axis.set_xlabel(xlabel, labelpad=8)
        axis.grid(axis="x", color=light, linewidth=.6)
        axis.set_axisbelow(True)
        axis.tick_params(axis="x", length=2.8, width=.6, pad=4)
        axis.tick_params(axis="y", length=0, pad=7)
        for spine in ("left", "right", "top"):
            axis.spines[spine].set_visible(False)
        axis.text(0, 1.26, letter, transform=axis.transAxes, weight="bold", fontsize=12)
        axis.text(.09, 1.27, title, transform=axis.transAxes, weight="normal", fontsize=10)

    def segment(axis, y, bounds, color, cap, linewidth):
        lo, hi = bounds
        axis.hlines(y, lo, hi, colors=color, linewidth=linewidth, zorder=3)
        ends = [lo] if lo == hi else [lo, hi]
        axis.vlines(ends, y-cap, y+cap, colors=color, linewidth=linewidth, zorder=4)

    setup(left, (0, 101.5), [0, 20, 40, 60, 80, 100],
          "Excluded weight among phantom histories (%)", "a", "DESY5 (T0)")
    positions = [5.12, 4.10, 3.08, 1.90, .88, -.14]
    labels = [f"{amplitude}  {ratio}" for amplitude, ratio in SETTINGS]
    left.set_yticks(positions, labels)
    left.axhline(2.49, color=light, linewidth=.6)
    for y, (amplitude, ratio) in zip(positions, SETTINGS, strict=True):
        for model, offset, color in (("CPL", .165, blue), ("smooth-bin", -.165, rust)):
            key = ("a", "exclusion_given_phantom", "DESY5_T0", model, amplitude, ratio, "")
            segment(left, y+offset, values[key], color, cap=.095, linewidth=1.35)
    left.legend(
        handles=[Line2D([], [], color=color, lw=1.35, label=label)
                 for color, label in ((blue, "CPL"), (rust, "Smooth bins"))],
        loc="lower left", bbox_to_anchor=(0, 1.035), borderaxespad=0,
        ncols=2, frameon=False, fontsize=8, handlelength=1.7,
    )

    setup(right, (60, 100), [60, 70, 80, 90, 100],
          "Phantom incidence (%)", "b", "Fixed-$N$ flexknot")
    positions = [4.70, 2.48, .26]
    right.set_yticks(positions, [label for _, _, label in LIKELIHOODS])
    for y in [1.37, 3.59]:
        right.axhline(y, color=light, linewidth=.6)
    for knots, offset, color in ((2, .31, blue), (3, -.31, rust)):
        label = str(knots)
        prior = values[("b", "prior_phantom_incidence", "unfiltered", "flexknot", "", "", label)]
        for x in dict.fromkeys(prior):
            right.axvline(x, color=color, linestyle=(0, (3.1, 2.6)), linewidth=.95, zorder=2)
        for y, (sample, _, _) in zip(positions, LIKELIHOODS, strict=True):
            key = ("b", "posterior_phantom_incidence", sample, "flexknot", "", "", label)
            segment(right, y+offset, values[key], color, cap=.185, linewidth=1.6)
    right.legend(
        handles=[
            Line2D([], [], color=color, linestyle="none", marker="|",
                   markersize=7, markeredgewidth=1.5, label=f"$N={knots}$")
            for knots, color in ((2, blue), (3, rust))
        ] + [Line2D([], [], color=dark, linestyle=(0, (3.1, 2.6)), lw=.95, label="Priors")],
        loc="lower left", bbox_to_anchor=(0, 1.035), borderaxespad=0,
        ncols=3, frameon=False, fontsize=8, handlelength=1.25,
        handletextpad=.4, columnspacing=1.2,
    )

    fig.savefig(output_dir / f"{STEM}.pdf", metadata={
        "Creator": Path(__file__).name, "CreationDate": None, "ModDate": None,
    })
    fig.savefig(output_dir / f"{STEM}.png", dpi=400, metadata={"Software": Path(__file__).name})
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=HERE)
    output_dir = parser.parse_args().output_dir.resolve()
    output_dir.mkdir(parents=True, exist_ok=True)
    values = read_plot_data()
    with TemporaryDirectory(prefix=".matplotlib-", dir=output_dir) as cache:
        render(values, cache, output_dir)


if __name__ == "__main__":
    main()
