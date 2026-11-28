# Claim-to-certificate index

This index gives the exact quantities behind the rounded numbers in the abstract and Sections 4–5. The time window is $a\in[1/3,1]$, or $0\le z\le2$. Class U requires $b<2$. C1 also requires $|b|\le1$. Both require $q>0$ and $|b|\le Rq$. The population numbers describe released GR-fitted samples, with phantom incidence separated from exclusion conditional on a phantom phase.

## How to find the values

- **CPL.** Run the command below from [reproduction/cpl/](reproduction/cpl/). **P** denotes its output JSON. Dataset names are **pantheonplus**, **union3**, **desy5**, **no_sn**. For each dataset, **p1/T0 or T30/pooled/ph** is the original U .04 baseline. **sweep/T0 or T30/pooled/class/ratio/ph** is the common-profile sweep. Each cell contains **W**, **E**, **C**, **unresolved**, and the exact **fraction** bracket $[E/W,1-C/W]$.
- **Smooth bins and flexknots.** **Q** denotes [replayed-results.json](reproduction/q/data/replayed-results.json), reproduced by [replay.py](reproduction/q/replay.py). The **arm_a** grid intersects two cohort-level brackets on the same integer weights, using the larger lower and smaller upper endpoint. The **arm_b** grid is a conflict-checked union of per-row certificates, reweighted only with the canonical stored anesthetic binary64 log weights and 192-bit outward Arb sums. The [Q replay guide](reproduction/q/README.md) distinguishes reaggregation of archived signs from interval reclassification.

~~~sh
# In reproduction/cpl, after installing its requirements
python -B -W error verify.py --json-out /tmp/cpl-counts.json
# In reproduction/q, after installing its requirements
python -B -W error replay.py > /tmp/q-results.json
cmp /tmp/q-results.json data/replayed-results.json
# Inspect one CPL grid cell with its literal fractional ratio key
jq '.pantheonplus.sweep.T30.pooled.U["3/50"].ph' /tmp/cpl-counts.json
~~~

T0 retains physical rows. T30 removes the first $\lfloor .30N_c\rfloor$ physical rows of each chain before weighting. The CPL verifier checks **356,578** physical rows. Summing the four T0 **arm_a/*/T0/retained_rows_by_chain** sets of counts in Q gives **523,321** rows. Summing the six **arm_b/*/rows** gives **166,449** unique dead/live rows. The smooth-bin edge centers are $0.7,1.4,2.1,10$ in redshift, with width $0.02$ and $w_4=-1$. [CPL verification](reproduction/cpl/verify.py) · [Smooth-bin source evaluator](reproduction/q/engine/card_q_core.py) · [Q replay](reproduction/q/replay.py)

## Local bound and comparison cap

| Paper claim | Exact check | Reproduction file |
|---|---|---|
| Strict $r>1/10$ at a stable nonnegative-enthalpy epoch, with $G_3=\gamma X$ and $K_X\le0$ | $b>0$ and $0<q<10b$, from $q=3u+10b-2h-b^2/2$ | [LocalEnthalpy.lean](reproduction/cubic/LocalEnthalpy.lean), **braiding_pos**, **strict_ratio** |
| Local positive-kinetic crossing at $r<.04$, with $c_s^2=47/19$ | $h=0$, $\dot h=2448691/88400>0$, $b=1/10$, $D=323/200$, $q=799/200$. Thus $r=20/799<1/25$ and $q/D=47/19$. | [Exact crossing output](reproduction/cubic/local_crossing.json), **examples/2/exact_at_crossing**. [Symbolic check and local existence](reproduction/cubic/LOCAL-EXAMPLES.md) |
| GW-motivated comparison value $R=.04$ | With the stated local conventions, $\lvert\alpha_B^{\rm Crem}\rvert=10^{-2}$ and $q=1/2$ give $r=(2/100)/(1/2)=1/25$. This is a stipulated comparison in the history test. | [CPL methods and benchmark scope](reproduction/cpl/METHODS.md) |

## CPL and smooth-bin exclusion

Every floor below is the minimum over the four selections and both trims for the stated cell.

| Paper claim | Exact fraction and limiting selection | Where to inspect |
|---|---|---|
| **99.32%** minimum CPL U .04 exclusion | $197740/199087$. Pantheon+ T30: **W=199087**, **E=197740**, **C=1261**, **unresolved=86**. | P **pantheonplus/p1/T30/pooled/ph** |
| **89.05%** minimum CPL U .06 exclusion | $177301/199087$, Pantheon+ T30 | P **pantheonplus/sweep/T30/pooled/U/3/50/ph**, **E/W** |
| **53.03%** minimum CPL U .08 compatibility | $89537/168839$, no-SN T30 | P **no_sn/sweep/T30/pooled/U/2/25/ph**, **C/W** |
| CPL weighted median critical U cap in **[.06,.08]** | In every selection the two preceding fractions are above $1/2$. Exclusion at .06 and a common profile at .08 bound the median of the critical infima. | P **sweep/** entries at **U/3/50** and **U/2/25** for all eight selections |
| **74.42%** minimum CPL C1 .10 exclusion | $148173/199087$, Pantheon+ T30 | P **pantheonplus/sweep/T30/pooled/C1/1/10/ph**, **E/W** |
| Smooth-bin phantom incidence **99.971–99.997%** and nominal prior about **87.50%** | Posterior extrema $410087/410205$ (DESY5 T0) and $246466/246474$ (no-SN T30). The nominal pre-viability prior interval is $[87499/100000,43751/50000]$. | Q **arm_a/desy5/T0/phase_incidence/ph**, **arm_a/no_sn/T30/phase_incidence/ph**, **headlines/arm_a_nominal_amplitude_prior_bracket** |
| **98.61%** minimum smooth-bin U .04 exclusion | DESY5 T30 has **W=289052**. The larger lower bound uses **E=285036**. The smaller upper bound uses **C=544** from the other implementation. Their intersection is $[285036/289052,288508/289052]$, displayed outward as **[98.6106%,99.8118%]**. | Q **arm_a/desy5/T30/grid/U_0.04/ph/marginal_intersection**. [Underlying counts](reproduction/q/data/arm-a-counts.json), **cohorts/desy5/T30/grid/U_0.04/ph** |
| **14.70 pp** minimum smooth-bin decrease from U .06 to U .08 | In no-SN T30, lower(.06) minus upper(.08) is $232054/246466-195819/246466=36235/246466$, about **14.701825 pp**. Compute the difference within each selection and trim, then take the minimum. | Q **arm_a/no_sn/T30/grid/**, **U_0.06/ph/marginal_intersection** lower and **U_0.08/ph/marginal_intersection** upper |
| **89.12%** minimum smooth-bin C1 .10 exclusion | $365499/410087$, DESY5 T0, about **89.127185%** | Q **arm_a/desy5/T0/grid/C1_0.10/ph/marginal_intersection** lower |

The CPL baseline permits a witness chosen for each admissible residual history. The CPL sweep requires a single witness across the physical residual family. In DESY5 T0 at U .04 they share **E=170053** out of **W=170346**. The baseline has **C=265**, so its bracket ends at $170081/170346$. The sweep has **C=39**, so its bracket ends at $170307/170346=56769/56782$. Figure 1 uses the sweep bracket. [CPL methods](reproduction/cpl/README.md) · [Exact figure data](figures/q_matched_constraints.tsv)

## Fixed-knot incidence and duration

The prior and incidence values in the text are rounded descriptive percentages. Exact outward posterior endpoints are in Q **arm_b/cohort/phase_incidence**, with cohort keys below. This accounts for the abstract's approximate **69–95%** range.

| Cohort key stem | $N=2$ incidence | $N=3$ incidence |
|---|---:|---:|
| **bao** (BAO only) | 94.72% | 94.43% |
| **bao_pantheonplus** | 68.79% | 70.38% |
| **bao_desy5** | 86.76% | 86.20% |
| **Unfiltered prior**, Q **headlines/arm_b_analytic_prior** | 86.30%, exact $308599/357604$ | 91.72%, enclosure $[9171674004608637/10^{16},4585837002304319/(5\times10^{15})]$ |

Append **_n2** or **_n3** to each cohort key stem. [Exact posterior incidence and prior endpoints](reproduction/q/data/replayed-results.json)

Short and long are split at total phantom duration $\tfrac12\ln3$, with equality assigned to long. At **U .06**, use the long lower endpoint minus the short upper endpoint separately in each of the six fixed likelihood/knot-count cohorts. The limiting DESY5 N3 result is
$$
\frac{7871412423946647-1370692735379489}{10^{16}}
=\frac{3250359844283579}{5000000000000000},
$$
or **65.00719688567158 pp**, supporting the reported floor **65.00 pp**. See Q **arm_b/bao_desy5_n3/grid/U_0.06/long** and **short**, and **headlines/arm_b_u006_long_minus_short_gap_floor**. At **U .04** all six intervals in **headlines/arm_b_duration_contrasts/U_0.04** contain zero. These are comparisons of conditional rates with separate short and long denominators. [Exact joint results](reproduction/q/data/replayed-results.json) · [Replay and weight convention](reproduction/q/README.md)

## Evidence added in version 2

- **Table 1.** The supplement gives all 376 brackets by selection, population, cap and method. The builder recounts the original evidence and checks its two versioned manifests. [Per-selection TSV](tables/exclusion_by_selection.tsv) · [Builder and definitions](tables/README.md)
- **Solver conventions.** Compare the scalar gradient numerator with the printed hi_class value on 103 nodes. The archived replay records the maximum and median residual for each reconstruction. [Method and fixture](reproduction/conventions/README.md) · [Replay output](reproduction/conventions/fresh-replay.json)
- **Local cubic bounds.** At zero scalar enthalpy, the linear-kinetic identities and subluminality give the signed speed bounds. On the regular branch, a ratio below one ninth also requires negative total potential and external energy. [Signed-speed declarations](reproduction/cubic/SignedSpeed.lean) · [Energy-budget declarations](reproduction/cubic/NonnegativeEnergy.lean). The theorem map states the premises and documents the constrained crossing examples. [Cubic replay](reproduction/cubic/README.md)
- **Extended windows.** The joint packages join certificate signs by physical row and account for the fixed original phantom weight. The individual packages document the directed proofs. [Joint CPL](reproduction/window/joint/cpl/README.md) · [Joint smooth bins](reproduction/window/joint/smooth/README.md) · [Individual replays](reproduction/window/README.md)

- **Idealized matter-era threshold.** The formal package gives the hypotheses for the exponential-forcing model, its strict threshold and the finite-window implications. [Lean declarations](reproduction/window/neon/lean/EarlierWindowProof.lean) · [Independent replay guide](reproduction/window/neon/README.md)
