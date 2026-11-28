# Local braiding and scalar-enthalpy bounds in cubic Horndeski theory

Erno Pirinen

This package reproduces two local bounds for a minimally coupled scalar with constant cubic coefficient, and three exact rolling examples with positive canonical kinetic coefficient. It separates the Lean implications from the covariant equations and from the ordinary differential equation argument for a local solution.

## Conventions and inputs

Use metric signature \((- + + +)\), \(X=-g^{\mu\nu}\partial_\mu\phi\partial_\nu\phi/2\), and \(\Box\phi=g^{\mu\nu}\nabla_\mu\nabla_\nu\phi\). The gravity and scalar part of the action is \(M^2\mathcal R/2+K(\phi,X)-G_3(\phi,X)\Box\phi\), with constant \(M>0\), \(G_3=\gamma X\) for constant \(\gamma\), and minimally coupled, separately conserved external matter. The background is regular flat FLRW with \(H>0\), proper-time velocity \(v=\dot\phi\), and e-fold coordinate \(N=\log a\). This convention corresponds to \(\gamma=-\beta/\Lambda_3^3\) for Wolf, Ferreira and García-García's choice \(K=\alpha X-V(\phi)\). [Wolf et al., Eqs. (2), (7), (9), (11) and Appendix A](https://arxiv.org/html/2509.17586v3) · [Deffayet et al., kinetic gravity braiding](https://arxiv.org/abs/1008.0048v2)

Define

\[
b=\alpha_B=\frac{\gamma v^3}{M^2H},\quad u=\frac{2XK_X}{M^2H^2},\quad h=\frac{\rho_\phi+p_\phi}{M^2H^2},\quad
D=\alpha_K+\frac32 b^2,\quad q=Dc_s^2,\quad \epsilon=\frac{\dot H}{H^2}.
\]

The regular scalar perturbation formulas use \(b\ne2\). The bounds involving the branch condition explicitly select \(b<2\). Linear no-ghost and gradient stability give \(D>0\) and \(q>0\). Positive scalar density gives \(1+w_\phi=(\rho_\phi+p_\phi)/\rho_\phi\). A sign-changing zero of \(h\) then gives a crossing of \(w_\phi=-1\). [Bellini and Sawicki, §3.3](https://arxiv.org/html/1404.3713v3#S3.SS3)

### Source expressions and local reduction

The homogeneous source gives \(\rho_\phi=2XK_X-K+6\gamma XHv\) and \(p_\phi=K-2\gamma X\dot v\). Thus, for \(J=\gamma v^2\dot v/(M^2H^2)\),

\[
h=u+3b-J,\qquad b_N=3J-\epsilon b.
\]

Set \(e=(\rho_{\rm ext}+p_{\rm ext})/(M^2H^2)\). Raychaudhuri gives \(-2\epsilon=h+e\). At \(\alpha_M=\alpha_T=0\), the Bellini–Sawicki numerator is \(q=(2-b)(-\epsilon+b/2)+b_N-e\). Eliminating \(e\) and \(J\) gives

\[
q=10b+3u-\frac{b^2}{2}-2h.
\]

The source and perturbation equations enter as prescribed physical relations. Lean verifies their algebraic substitution, the proper-time derivative, and its conversion on a continuous local inverse e-fold chart. The derivative calculation divides by \(M,H\), with no division by \(v\). [Bellini and Sawicki, §3.3](https://arxiv.org/html/1404.3713v3#S3.SS3) · [Wolf et al., Eqs. (2), (9), (11)](https://arxiv.org/html/2509.17586v3#S3)

## Results and theorem map

- **Nonpositive kinetic derivative, W.** For \(u\le0\), \(h\ge0\), and \(q>0\), `LocalEnthalpy.braiding_pos` and `strict_ratio` give \(b>0\) and \(|b|/q>1/10\). `zero_braiding_unstable` covers \(b=0\). Under a cap \(|b|\le Rq\), `necessary_enthalpy` gives \(2h\le (10R-1)q-b^2/2+3u\), and `small_cap_forces_phantom` forces \(h<0\) at \(R\le1/10\) when \(u\le0,q>0\). The identity is `polynomial_identity`, with the physical inputs connected by `source_enthalpy`, `braiding_proper_time`, `efold_proper_time`, `braiding_efold_chart`, `raychaudhuri_normalization`, and `sound_from_friedmann`.
- **Enthalpy-dependent refinement.** `FableCorollary.enthalpy_ratio_bound` gives \(h<25\) and \(|b|/q\ge1/(10-2\sqrt h)\) under W's pointwise hypotheses. `enthalpy_ratio_equality` characterizes equality by \(u=0\) and \(b=2\sqrt h\). At \(h=0\), `zero_enthalpy_strict_ratio` verifies the strict baseline.
- **Positive linear kinetic term and optional speed ceiling, W2.** For \(K=\alpha X-V\), \(\alpha>0\), and \(v\ne0\), `PositiveCanonical.rolling_u_positive` gives \(u>0\). The model now supplies \(D=u+6b+3b^2/2\) as a premise. At \(h=0\), imposing \(q>0\) and \(q\le D\) gives \(u\le b^2-2b\) and \(q\le(5/2)b^2+4b\). `forbidden_interval` excludes \(b\in[-8/5,2]\). For \(D>0\), \(q\le D\) is equivalent to the optional condition \(c_s^2\le1\). `cap_one_amplitude_impossible` excludes \(|b|\le1\) at that epoch.
- **Ratio cap on \(b<2\).** `PositiveCanonical.cap_amplitude_bound` adds \(|b|\le Rq\) and concludes \(R>0\) and \(b\le-(2/5)(4+1/R)\). `cap_004` and `cap_010` give \(b\le-11.6\) and \(b\le-5.6\) for caps at most \(0.04\) and \(0.10\). `cap_bound_equality_speed` gives \(q=D\) if the amplitude bound is attained. These are necessary local conditions. The kinetic denominator in this calculation assumes \(K_{XX}=0\).
- **Massless high-wavenumber response.** With the W hypotheses and the quasi-static input \(\mu_\infty=1+b^2/(2q)\), [`CubicCorollaries.lean`](CubicCorollaries.lean) proves \(10r=\mu_\infty+(2h-3u)/q\) in `CubicCorollaries.response_identity` and \(r\ge\mu_\infty/10\) in `CubicCorollaries.response_ratio_lower`.
- **Rolling at zero enthalpy.** `CubicCorollaries.cubic_J_eq_b_mul_s` gives \(J=bs\) for \(s=\dot v/(Hv)\) at a rolling point. For the linear kinetic model with \(h=0\), \(b>0\), and \(q>0\), `CubicCorollaries.crossing_roll_and_speed` derives \(s=(1/r-1+b/2)/3\) and \(c_s^2=3/[1+(8+5b)r]\). With \(b<2\) and \(r\le1/25\), `CubicCorollaries.capped_regular_crossing_bounds` gives \(s>8\) and \(c_s^2>75/43>1.74\).
- **Local positive-kinetic crossings.** [`LOCAL-EXAMPLES.md`](LOCAL-EXAMPLES.md) gives three rational initial states for the constrained covariant background flow. [`local_crossing.py`](local_crossing.py) checks its symbolic identities and the exact point data. Existence of a local solution and preservation of the strict inequalities follow from the smooth local ODE argument given there. This is a separate check from the Lean implications.

The ratio caps are specified hypotheses. The bounds and local examples provide no fitted-history selection, global trajectory, likelihood, or universal requirement on scalar speed.

## Reproduction

Install Lean 4.24.0 and build the Mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` given in `lakefile.toml`. With `elan` and Lake available, obtain the compatible Mathlib dependencies and cache using `lake update` and `lake exe cache get` from this directory. Then run

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
PYTHON=.venv/bin/python bash replay.sh
```

The [recorded replay](REPLAY.txt) used Linux, Lean 4.24.0, Python 3.13.15, and SymPy 1.14.0 with an already built Mathlib library. The replay compiles fresh proof copies with `-j1 --trust=0 -DwarningAsError=true`, audits every theorem against the standard Lean axiom set, and compares the exact Python output with `local_crossing.json`. `LEAN` and `LAKE` select local executables. An absolute, colon-separated `LEAN_PATH` for an existing compatible Mathlib build bypasses Lake dependency discovery. Use an absolute `PYTHON` path for an interpreter outside the shell search path. For the symbolic examples alone, run `python3 -B -W error local_crossing.py` in the installed Python environment.

## Contributions

- **GPT-6.2 Astra** developed the baseline W reduction and the derivative and clock checks, independently derived W2 and its negative-branch cap inequality, provided the corresponding Lean transcriptions, and constructed the negative-curvature quadratic local example.
- **Claude Fable 5.2** independently derived W, supplied the enthalpy-dependent refinement and tracker comparison, and reviewed the physical interpretation.
- **Claude Opus 5.5** independently derived W and W2, cross-checked the published sign convention and tracker, and constructed the massive quadratic local example with a nonzero offset.
- **Gemini 4 Neon** reviewed W, independently derived W2, and separately constructed the pure quadratic local example with zero offset.

The underlying field equations and perturbation conventions come from the cited literature.
