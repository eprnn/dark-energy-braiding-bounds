# Numerical and formal methods

## Matched background

Write $a=(1+z)^{-1}\in[1/3,1]$, $E=H/H_0$, and $w(a)=w_0+w_a(1-a)$. For each chain row use the printed $H_0$, $\omega_b$, $\omega_c$, and $\Omega_{\rm DE}$ to set $\Omega_{bc}=(\omega_b+\omega_c)/(H_0/100)^2$, $U_0=1-\Omega_{bc}-\Omega_{\rm DE}$, and
$$
X(a)=a^{-3(1+w_0+w_a)}\exp[3w_a(a-1)],\qquad
E^2=\Omega_{bc}a^{-3}+\Omega_{\rm DE}X+\rho_{\rm res}(a)/\rho_{\rm crit,0}.
$$
The residual is a conserved minimally coupled component with $0\le P_{\rm res}\le \rho_{\rm res}/3$. Thus $U_0a^{-3}\le\rho_{\rm res}/\rho_{\rm crit,0}\le U_0a^{-4}$. The stability gradient source after the matched sector cancels is $S=3\Omega_{\rm DE}X(1+w)/E^2$. With $N=\log a$, $\epsilon=d\log E/dN$, and Bellini–Sawicki braiding $b=\alpha_B$, the gradient numerator takes the form
$$
q=\frac{1}{E}\frac{d}{da}(aEb)-\tfrac12 b^2+S
  =b_{,N}+(1+\epsilon)b-\tfrac12 b^2+S .
$$
Both amplitude classes use free endpoints and require $q>0,\ |b|\le R_cq$. U requires $b<2$. C1 adds $|b|\le1$, which entails regularity. Exclusion requires incompatibility for every admitted conserved background. A sweep compatibility label supplies one regular $b(a)$ satisfying the guards for the whole background band of that draw. Matching a single expansion to its own residual is essential to the cancellation. [Bellini and Sawicki](https://arxiv.org/abs/1404.3713v3)

## Proof-bearing numerical checks

**Baseline.** A continuous piecewise-$C^1$ nonnegative trial $v$ with zero endpoints gives the necessary inequality
$$
0\le\int_{1/3}^{1}
   \left[
     E\,\frac{\max(0,2a|v'|-v/R_c)^2}{2}
     +\frac{3\Omega_{\rm DE}X(1+w)}{E}\,v^2
   \right] da .
$$
It follows by integrating $Ev^2(q-|b|/R_c)\ge0$ by parts and maximizing the remaining quadratic in $|b|v$. A strictly negative outward upper bound rules out a solution across the band. The penalty uses $E_{\rm hi}$. The signed source uses $1/E_{\rm hi}$ on its negative part and $1/E_{\rm lo}$ on its nonnegative part. Positive-endpoint rows have $b=0$ as an analytic witness. A separate piecewise exponential witness test checks compatibility in shallow phantom cases. The independent baseline replay keeps the archived continuous sinh trial family, replacing floating selected extrema with exact integer outer hulls at scale $10^9$ and taking the minimum of the two outward lower wing bounds. It matches every independent baseline sign on the official rows. The final baseline ledger also includes directed lower-barrier exclusions and smooth compatible histories established in the primary calculation. [Baseline interval source](methods/p1_interval.py) · [Strict replay](reclassify.py)

**Sweep.** The interval method transforms the necessary differential inequality in $b$ to an order-preserving comparison in $\theta=\arctan b$. It verifies a lower barrier with Arb across the residual derivative interval and a closed time cover. An overtaken branch limit $\arctan 2$ for U or $\pi/4$ for C1 certifies exclusion. For compatibility, it verifies the entire proposed fixed $\theta(N)$ profile with positive gradient/ratio slack and the corresponding amplitude bound. Parameter boxes formed from outward dyadic bounds enclose each exact decimal row. Floating calculations propose witnesses or order the search. The accepted sign uses Arb. The sweep also has primary certificates from other clipped trial integrals, compactified comparison and fixed witness families. The deposited union combines labels from the two ledgers and checks them for conflicting signs. [Sweep interval source](methods/sweep_interval.py) · [Label and closure checks](verify.py)

## What is reproducible from this release

The packaged weights and status arrays reproduce the complete baseline and joint sweep integer accounting. The optional chain check independently reconstructs all memberships from official data. The two full-data Arb replays can regenerate their respective independent baseline and sweep labels, including unresolved signs. Those independent labels cover subsets of the full headline certificates. The primary calculation is represented here by its audited archived row signs and source hashes. Rerunning its original search lanes would require their candidate and receipt collection. The sweep source preserves its historical internal synthetic B1 control at $w_0=-0.752$. The study separately checked the registered $-0.750$ control in [controls.py](controls.py). The exact-decimal empirical replay uses the official input rows.

The formal files were built with Lean 4.24.0, trust 0, and warnings as errors against Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The baseline module covers the residual sandwich, cancellation, and dual inequality. The sweep modules cover the ratio and class ordering, the capped test, and scalar comparison. One sweep module states its three-piece integral result with derivatives at the shared knots. The finite-partition module handles separate one-sided derivatives. The formal proofs address the abstract inequalities, while the row-level signs also rely on the interval inputs and closed-cell checks.

~~~sh
python -B -W error check_lean.py /path/to/built/mathlib --lean /path/to/lean
~~~

The formal checker expects ordinary Mathlib and dependency `.olean` files under `.lake`. Its optional `--overlay` adds compiled dependencies from the same revision. It rebuilds the proof sources in a temporary directory and checks the theorem dependencies against `propext`, `Classical.choice`, and `Quot.sound`. [Lean toolchain](https://github.com/leanprover/lean4/tree/797c613eb9b6d4ec95db23e3e00af9ac6657f24b) · [Pinned Mathlib](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7)
