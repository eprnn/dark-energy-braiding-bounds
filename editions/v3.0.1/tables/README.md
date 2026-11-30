# Certified exclusion table and supplement

Use `\input{table1.tex}` in the manuscript’s results section. The table uses booktabs and has label tab:certified-grid. Each model column gives the outward-rounded envelope of the separate phantom-conditioned brackets. The lower and upper endpoints can come from different selections or trims. Dashes mark settings absent from the released grid.

The supplement has one row for each released selection, trim or knot count, class, cap, method and population. “Phantom” means any \(w<-1\) on \(0\le z\le2\). “All” uses the entire retained cohort. The lower and upper fields are exact rational fractions on the 0–1 scale. They represent \([E/W,1-C/W]\), with excluded weight \(E\), compatible weight \(C\) and full eligible weight \(W\), including unresolved cases. Row counts are unweighted. Blank fields indicate an inapplicable trim or knot count, or a population row count or integer weight unavailable in the released account. Flexknot endpoints are the exact outward rational enclosures of the archived nominal nested weights.

- Flat CPL and smooth bins use DESI DR2 BAO+CMB with Pantheon+, Union3, DESY5 or no supernovae. T0 uses all physical rows. T30 removes the first \(\lfloor0.30 N_c\rfloor\) physical rows per chain before weighting. The grid uses a common profile across the allowed separately conserved residual sector. Its pressure obeys \(0\le p_{\rm res}\le \rho_{\rm res}/3\). Smooth-bin brackets intersect the two independent marginal certificates. The distinct CPL U 0.04 baseline allows a witness for each allowed residual separately and appears only in the supplement.
- Flexknot uses BAO only, BAO+Pantheon+, and BAO+DESY5, with separate \(N=2\) and \(N=3\) fits and flat dust plus dark energy. The conflict-checked union uses the same canonical nominal nested weights within each cohort. Its “all” brackets are reported directly by the released replay for every tested grid cell. Each likelihood, trim and knot order keeps its own denominator.
- Both classes require \(q>0\) and \(|b|\le Rq\) throughout the window at fixed Planck mass and luminal tensor speed. U requires \(b<2\), and C1 also requires \(|b|\le1\). The brackets quantify finite-sample certification on the released GR histories. Sampling and nested shrinkage variability are separate quantities. Compatibility is a background-level witness on this window with free endpoint values. A longer window or a covariant realization requires additional checks.

## Reproduce

Use Python 3.12 with the released requirements (NumPy 2.5.5 and python-flint 0.9.0). Run from the repository root. The builder verifies the original CPL and non-CPL evidence against their v1.0.1 manifest digests.

    python -B -W error tables/build_tables.py . --check

Omit `--check` to regenerate root `table1.tex` and `tables/exclusion_by_selection.tsv`. Use --out DIR to choose another output directory. The script verifies both released study manifests, runs their regular archive accounting, checks the non-CPL replay byte-for-byte and checks all 48 shared smooth-bin/CPL difference brackets against the independently recounted CPL values. It then writes Table 1 and all 376 separate ledger brackets. It replays the arithmetic on released classification evidence.
