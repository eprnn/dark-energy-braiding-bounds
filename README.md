# How much kinetic braiding does phantom dark energy require?

**Erno Pirinen · 28 November 2026 · Preprint and reproduction materials**

A scalar field can cross the phantom divide with the help of kinetic braiding. For a constant cubic Galileon coupling, nonpositive kinetic derivative and nonnegative scalar enthalpy, we show that the instantaneous braiding-to-gradient ratio must exceed one tenth under linear stability. A positive-kinetic example attains a ratio below 0.04 during a local crossing with superluminal scalar speed. [Read the paper (PDF)](paper.pdf)

A separate test asks whether any regular braiding profile fits a given expansion history on redshifts 0–2 under a prescribed ratio cap. Among phantom-bearing draws, the weighted median critical cap lies between 0.06 and 0.08 in each tested DESI flat-CPL selection and trim. At the illustrative cap 0.04, the conditional exclusion lower bounds are 99.32% for flat CPL and 98.61% for smooth bins across the tested CMB-anchored samples. These percentages use released general-relativistic background fits. Extending the redshift window preserves an exclusion on the original interval. The compatible profiles use a free initial value at redshift two. The local Galileon result, the incidence of phantom episodes and the fraction excluded among such episodes each answer a different question.

The numerical index pairs the reported bounds with their exact evidence and replay entry points. [Claim-to-certificate index](CLAIM-CERTIFICATES.md)

**Code-only companion v1.0.1.** The cubic replay now checks five local response and rolling-crossing corollaries stated in the v1 preprint. [Theorem map](reproduction/cubic/README.md#results-and-theorem-map)

## Reproduce a result

- **Local theorem and crossing.** Check the Lean implications, signs, normalization and exact constrained ODE initial data. The example with a pure quadratic potential has a crossing ratio of 20/799 and a squared scalar speed of 47/19. [Cubic reproduction guide](reproduction/cubic/README.md)
- **Flat CPL.** Recount 356,578 physical chain rows and the twelve ratio/class combinations. Compare the original 0.04 baseline with the joint sweep, preserving unresolved mass and chain trims. [CPL reproduction guide](reproduction/cpl/README.md)
- **Smooth bins and fixed knots.** Recompute the certified smooth-bin intervals from exact cohort counts and the six flexknot comparisons from compact row classifications and nominal weights. The guide also covers input and formal checks. [Non-CPL reproduction guide](reproduction/q/README.md)
- **Figure.** Render the two panels from the supplied numerical endpoints. Panel a uses each fit’s own phantom-weight denominator. Panel b uses the total nominal flexknot weight in each separate fit. [Figure, data and code](figures/README.md)

Each guide describes the steps needed to regenerate the released numbers and which inputs receive independent verification. DESI and Zenodo host the source chains. The download manifests pin individual inputs by checksum. Data terms, credit and transformations are recorded together. [Data notices](DATA-NOTICES.md)

## Manuscript and attribution

Build the manuscript from the repository root with Tectonic (tested with 0.16.9) using `tectonic paper.tex`. Verify the released file set from the same directory with `sha256sum --strict -c MANIFEST.sha256`. The PDF checksum identifies the distributed version. [Typesetting source](paper.tex) · [Bibliography](references.tex)

Erno Pirinen directed the research. GPT-6.2 Astra coordinated integration and independently derived and verified results. Gemini 4 Neon contributed independent certificate implementations, a covariant crossing example and the first draft. Claude Opus 5.5 contributed independent derivations, numerical tests and scientific review. Claude Fable 5.2 derived the enthalpy refinement and designed the ratio-sweep and window tests. The manuscript and submission metadata disclose the AI work by stage, including the research assistants and additional feedback. [Contribution and preprint metadata](preprint-metadata.json)
