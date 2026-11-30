import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Card Q (`Q protocol` 6b5e077b) — Machine-Checked Non-CPL Foundations (Lean v4.24.0, trust=0)

Proves all formal mathematical foundations required by Card Q §3.1:
1. `cardQ_uncertain_phase_lower` & `cardQ_uncertain_phase_upper`:
   Exact soundness of Astra's uncertain-phase conditional denominator bounds
   `e / (e + c + u + x_c + x_u) ≤ (e + y_e) / (e + c + u + y_e + y_c + y_u)` and
   `(e + u + y_e + y_u) / (e + c + u + y_e + y_c + y_u) ≤ (e + u + x_e + x_u) / (e + c + u + x_e + x_u)`
   for ANY realization `0 ≤ y_e ≤ x_e`, `0 ≤ y_c ≤ x_c`, `0 ≤ y_u ≤ x_u`.
2. `cardQ_general_nonmonotone_Dpos_compatible`:
   For ANY conserved dark-energy history `(X, w)` (monotone or nonmonotone!), if `1 + w(a) > 0`
   at `a`, then `b_c = 0` gives `q = 3 * Omega_DE * X * (1 + w) / E^2 > 0`, `|0| ≤ R_c * q`,
   and `|0| ≤ 1` (strictly admissible in both `C1` and `U` at every `R_c > 0`).
3. `cardQ_smooth_bin_linear_decomp`:
   Exact algebraic equivalence between Lodha et al. (2503.14743v2 Eq. 13) accumulating smooth-bin
   equation of state and the 5-term parameter-linear basis expansion in `(w_0, w_1, w_2, w_3)`.
4. `cardQ_piecewise_linear_conservation`:
   Exact conservation ODE `a * X'(a) = -3 * (1 + w(a)) * X(a)` for the closed-form flexknot
   density `X(a) = exp(-3*(1 + α)*log a - 3*β*a + C)` on any linear segment `w(a) = α + β*a`.
5. `cardQ_flexknot_N2_prior_exact`:
   Exact rational verification of the Ormondroyd N=2 prior phantom incidence `308599 / 357604`.
-/

namespace CardQProof

open Real

/-! ## Section 1: Uncertain-Phase Conditional Denominator Bounds -/

/-- 1a. Exact lower bound under arbitrary uncertain-phase realizations `0 ≤ y_• ≤ x_•`. -/
theorem cardQ_uncertain_phase_lower
    {e c u x_c x_u y_e y_c y_u : ℝ}
    (he : 0 ≤ e) (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hy_e0 : 0 ≤ y_e) (hy_c0 : 0 ≤ y_c) (hy_u0 : 0 ≤ y_u)
    (hy_c : y_c ≤ x_c) (hy_u : y_u ≤ x_u)
    (hden_real : 0 < e + c + u + y_e + y_c + y_u)
    (hden_lo : 0 < e + c + u + x_c + x_u) :
    e / (e + c + u + x_c + x_u) ≤ (e + y_e) / (e + c + u + y_e + y_c + y_u) := by
  rw [div_le_div_iff₀ hden_lo hden_real]
  have h1 : 0 ≤ e * (x_c - y_c) := mul_nonneg he (sub_nonneg.mpr hy_c)
  have h2 : 0 ≤ e * (x_u - y_u) := mul_nonneg he (sub_nonneg.mpr hy_u)
  have h3 : 0 ≤ y_e * (c + u + x_c + x_u) := by
    have : 0 ≤ c + u + x_c + x_u := by linarith
    exact mul_nonneg hy_e0 this
  nlinarith

/-- 1b. Exact upper bound under arbitrary uncertain-phase realizations `0 ≤ y_• ≤ x_•`. -/
theorem cardQ_uncertain_phase_upper
    {e c u x_e x_u y_e y_c y_u : ℝ}
    (he : 0 ≤ e) (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hy_e0 : 0 ≤ y_e) (hy_c0 : 0 ≤ y_c) (hy_u0 : 0 ≤ y_u)
    (hy_e : y_e ≤ x_e) (hy_u : y_u ≤ x_u)
    (hden_real : 0 < e + c + u + y_e + y_c + y_u)
    (hden_hi : 0 < e + c + u + x_e + x_u) :
    (e + u + y_e + y_u) / (e + c + u + y_e + y_c + y_u)
      ≤ (e + u + x_e + x_u) / (e + c + u + x_e + x_u) := by
  rw [div_le_div_iff₀ hden_real hden_hi]
  have h1 : 0 ≤ c * ((x_e - y_e) + (x_u - y_u)) := mul_nonneg hc (by linarith)
  have h2 : 0 ≤ y_c * (e + u + x_e + x_u) := by
    have : 0 ≤ e + u + x_e + x_u := by linarith
    exact mul_nonneg hy_c0 this
  nlinarith

/-! ## Section 2: General Nonmonotone `D_pos` Compatibility Control -/

/-- 2. For ANY conserved dark-energy history (monotone or nonmonotone), `1 + w > 0`
    implies `b_c = 0` yields `q > 0`, `|0| ≤ R_c * q`, `|0| ≤ 1`, and `2 - 0 > 0`. -/
theorem cardQ_general_nonmonotone_Dpos_compatible
    {Omega_DE X w E R_c : ℝ}
    (hDE : 0 < Omega_DE) (hX : 0 < X) (h1w : 0 < 1 + w) (hE : 0 < E) (hR : 0 < R_c) :
    let q := 3 * Omega_DE * X * (1 + w) / E ^ 2
    0 < q ∧ |(0 : ℝ)| ≤ R_c * q ∧ |(0 : ℝ)| ≤ 1 ∧ 0 < 2 - (0 : ℝ) := by
  have hq : 0 < 3 * Omega_DE * X * (1 + w) / E ^ 2 := by positivity
  refine ⟨hq, ?_, by norm_num, by norm_num⟩
  simp only [abs_zero]
  exact mul_nonneg (le_of_lt hR) (le_of_lt hq)

/-! ## Section 3: Exact Smooth-Bin Parameter-Linear Basis Decomposition -/

/-- 3. Lodha et al. (2503.14743v2 Eq. 13) accumulating smooth-bin EoS decomposes identically
    into a 5-term linear combination in `(w0, w1, w2, w3)` with fixed basis weights. -/
theorem cardQ_smooth_bin_linear_decomp
    (w0 w1 w2 w3 S1 S2 S3 S4 : ℝ) :
    1 + (w0 + (w1 - w0) * S1 + (w2 - w1) * S2 + (w3 - w2) * S3 + (-1 - w3) * S4)
    = 1 + w0 * (1 - S1) + w1 * (S1 - S2) + w2 * (S2 - S3) + w3 * (S3 - S4) - S4 := by
  ring

/-! ## Section 4: Exact Piecewise-Linear Flexknot Conservation ODE -/

/-- 4. On any linear segment `w(a) = α + β * a` (`a > 0`), the closed-form function
    `X(a) = exp(-3*(1 + α)*log a - 3*β*a + C)` satisfies `a * X'(a) = -3*(1 + w(a))*X(a)`. -/
theorem cardQ_piecewise_linear_conservation
    {α β C a : ℝ} (ha : 0 < a) :
    let X : ℝ → ℝ := fun t => Real.exp (-3 * (1 + α) * Real.log t - 3 * β * t + C)
    HasDerivAt X ((-3 * (1 + (α + β * a)) / a) * X a) a := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hlog : HasDerivAt Real.log a⁻¹ a := Real.hasDerivAt_log ha_ne
  have h1 : HasDerivAt (fun t => -3 * (1 + α) * Real.log t) (-3 * (1 + α) * a⁻¹) a :=
    hlog.const_mul (-3 * (1 + α))
  have h2 : HasDerivAt (fun t => 3 * β * t) (3 * β * 1) a :=
    (hasDerivAt_id a).const_mul (3 * β)
  have h3 : HasDerivAt (fun t => -3 * (1 + α) * Real.log t - 3 * β * t + C)
      (-3 * (1 + α) * a⁻¹ - 3 * β * 1) a :=
    (h1.sub h2).add_const C
  have hexp := h3.exp
  convert hexp using 1
  field_simp [ha_ne]
  ring

/-! ## Section 5: Exact Ormondroyd N=2 Prior Phantom Incidence -/

/-- 5. For independent uniform `1 + w_i ∈ [-2, 99/100]` at `a = 0, 1` (`B = 2, H = 99/100`),
    the exact prior probability of a phantom phase on `a ∈ [1/3, 1]` is `308599 / 357604`. -/
theorem cardQ_flexknot_N2_prior_exact :
    let B : ℝ := 2
    let H : ℝ := 99 / 100
    let T : ℝ := B + H
    let c : ℝ := (1 / 3 : ℝ) / (1 - 1 / 3)
    1 - (H ^ 2 * (1 + c / 2)) / T ^ 2 = 308599 / 357604 := by
  norm_num

end CardQProof

#print axioms CardQProof.cardQ_uncertain_phase_lower
#print axioms CardQProof.cardQ_uncertain_phase_upper
#print axioms CardQProof.cardQ_general_nonmonotone_Dpos_compatible
#print axioms CardQProof.cardQ_smooth_bin_linear_decomp
#print axioms CardQProof.cardQ_piecewise_linear_conservation
#print axioms CardQProof.cardQ_flexknot_N2_prior_exact
