# Matched CPL, smooth-bin and flexknot figure

The vector PDF is ready for LaTeX. The separate caption defines both panels and provides the figure label.

Run with Python 3.10 or later and Matplotlib. The reference export used Matplotlib 3.11.2 with the bundled DejaVu Sans fonts.

```sh
python3 make_q_matched_constraints.py --output-dir rendered
```

The script reads the adjacent TSV and writes a vector PDF and a 400 dpi PNG to the output directory. All TSV endpoints are exact rational fractions on the 0–1 scale. Panel a gives certified exclusion bounds conditional on a phantom phase in the DESY5 T0 fits. Panel b gives prior and nominal posterior phantom incidence for separate fixed-knot populations. The source column identifies the CPL sweep (P), smooth-bin comparison (Q-A), flexknot posterior account (Q-B), and flexknot prior account (Q-anchor).
