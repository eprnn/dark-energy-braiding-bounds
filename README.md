# How much kinetic braiding does phantom dark energy require? Local bounds for a cubic Galileon and a finite-window test on DESI DR2 expansion histories

## Revised preprint · 12 December 2026

This preprint updates the layout, AI contributions and verification statement. It has not been peer reviewed.

**How much kinetic braiding does phantom dark energy require? Local bounds for a cubic Galileon and a finite-window test on DESI DR2 expansion histories** · v3.0.2

[PDF](editions/v3.0.2/paper.pdf) · [Source](editions/v3.0.2/paper-source.zip) · [Changes](editions/v3.0.2/EDITION-NOTES.md) · [GitHub release](https://github.com/eprnn/dark-energy-braiding-bounds/releases/tag/v3.0.2) · [Paper page](https://ernopirinen.com/research/dark-energy-braiding-bounds/) · [Zenodo](https://doi.org/10.5281/zenodo.25127667)

## Research and earlier materials

<!-- manuscript-edition:start -->
**Edition v3.0.1.** The first-page AI disclosure notice now aligns with the abstract. The scientific content is unchanged.

[Previous PDF](paper.pdf) · [Editable source](editions/v3.0.1/paper.tex) · [Reproduction guide](editions/v3.0.1/README.md)

[GitHub release](https://github.com/eprnn/dark-energy-braiding-bounds/releases/tag/v3.0.1) · [alphaXiv](https://www.alphaxiv.org/abs/2611.dark-energy-braiding-boundsv4) · [Earlier edition](https://github.com/eprnn/dark-energy-braiding-bounds/releases/tag/v3.0.0) · [Zenodo](https://doi.org/10.5281/zenodo.24695981)
<!-- manuscript-edition:end -->

**Erno Pirinen · 28 November 2026 · Preprint and reproduction materials**

A scalar field can cross the phantom divide with the help of kinetic braiding. For a constant cubic Galileon coupling, nonpositive kinetic derivative and nonnegative scalar enthalpy, we show that the instantaneous braiding-to-gradient ratio must exceed one tenth under linear stability. A positive-kinetic example attains a ratio below 0.04 during a local crossing with superluminal scalar speed. [Read the paper (PDF)](paper.pdf)

A separate test asks whether any regular braiding profile fits a given expansion history on redshifts 0–2 under a prescribed ratio cap. Among phantom-bearing draws, the weighted median critical cap lies between 0.06 and 0.08 in each tested DESI flat-CPL selection and trim. At the illustrative cap 0.04, the conditional exclusion lower bounds are 99.32% for flat CPL and 98.61% for smooth bins across the tested CMB-anchored samples. These percentages use released general-relativistic background fits. Extending the redshift window preserves an exclusion on the original interval. The compatible profiles use a free initial value at redshift two. The local Galileon result, the incidence of phantom episodes and the fraction excluded among such episodes each answer a different question.

The numerical index pairs the reported bounds with their exact evidence and replay entry points. [Claim-to-certificate index](CLAIM-CERTIFICATES.md)

Extending the DESY5 flat-CPL histories to redshift four shifts their weighted median critical-cap bracket to [0.12, 0.14], conditional on extrapolating the fitted law. For the separate DESY5 smooth-bin histories the extended-window bracket is [0.10, 0.18]. The original classification evidence remains available in the [v1.0.1 companion](https://github.com/eprnn/dark-energy-braiding-bounds/tree/v1.0.1).

## Reproduce a result

- **Local theorem and crossing.** Check the Lean implications, signs, normalization and exact constrained ODE initial data. The example with a pure quadratic potential has a crossing ratio of 20/799 and a squared scalar speed of 47/19. [Cubic reproduction guide](reproduction/cubic/README.md)
- **Flat CPL.** Recount 356,578 physical chain rows and the twelve ratio/class combinations. Compare the original 0.04 baseline with the joint sweep, preserving unresolved mass and chain trims. [CPL reproduction guide](reproduction/cpl/README.md)
- **Smooth bins and fixed knots.** Recompute the certified smooth-bin intervals from exact cohort counts and the six flexknot comparisons from compact row classifications and nominal weights. The guide also covers input and formal checks. [Non-CPL reproduction guide](reproduction/q/README.md)
- **Table 1 and per-selection brackets.** Replay the archived classifications and recover all 376 brackets with their separate denominators. [Table replay](tables/README.md) · [Machine-readable supplement](tables/exclusion_by_selection.tsv)
- **Solver conventions.** Reconstruct the scalar gradient numerator on a pinned hi_class tracker and compare both numerical diagnostics with its native output. [Replay guide](reproduction/conventions/README.md) · [Fresh replay](reproduction/conventions/fresh-replay.json)
- **Earlier-window comparison.** Replay the flat-CPL and smooth-bin calculations on the original DESY5 cohort. [Window replay guide](reproduction/window/README.md)
- **Figure.** Render the two panels from the supplied numerical endpoints. Panel a uses each fit’s own phantom-weight denominator. Panel b uses the total nominal flexknot weight in each separate fit. [Figure, data and code](figures/README.md)

Each guide describes the steps needed to regenerate the released numbers and which inputs receive independent verification. DESI and Zenodo host the source chains. The download manifests pin individual inputs by checksum. Data terms, credit and transformations are recorded together. [Data notices](DATA-NOTICES.md)

## Manuscript and attribution

Build the manuscript from the repository root with Tectonic (tested with 0.16.9) using `tectonic paper.tex`. Verify the released file set from the same directory with `sha256sum --strict -c MANIFEST.sha256`. The PDF checksum identifies the distributed version. [Typesetting source](paper.tex) · [Bibliography](references.tex)

Erno Pirinen directed the research. GPT-6.2 Astra coordinated integration and independently derived and verified results. Gemini 4 Neon contributed independent certificate implementations, a covariant crossing example, the idealized matter-era threshold proof and the first draft. Claude Opus 5.5 contributed independent derivations, numerical tests and scientific review. Claude Fable 5.2 derived the enthalpy refinement and designed the ratio-sweep and window tests, and forecast the CPL shift before the longer-window runs. The manuscript and submission metadata disclose the AI work by stage, including the research assistants and additional feedback. [Contribution and preprint metadata](preprint-metadata.json)
