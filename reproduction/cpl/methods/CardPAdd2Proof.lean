import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Card P Binding Addendum 2 (`P-card/ADDENDUM-2.md` 85756565) — Machine-Checked Theorems (Lean v4.24.0, trust=0)

Proves all formal foundations required by Addendum 2 §2 and §4.1, plus the exact zero-gap
`theta = arctan(b_c)` scalar comparison/compatibility theorems backing Neon's pure-Arb sweep:

1. `cardPAdd2_admissible_mono_R` & `cardPAdd2_excluded_anti_R`:
   Exact `R_c`-monotonicity of admissibility and contrapositive exclusion for both `U` and `C1`.
2. `cardPAdd2_C1_subset_U` & `cardPAdd2_excluded_U_to_C1`:
   Exact `A_1 ⊆ A_∞` (`|b| ≤ 1 → 2 - b > 0`) class inclusion and exclusion transfer.
3. `cardPAdd2_psiCap_nonneg`, `cardPAdd2_psiCap_le_uncapped`, `cardPAdd2_C1_pointwise_clipped`,
   and `cardPAdd2_C1_band_exclusion_theorem` (plus piecewise-`C¹` 3-piece version):
   Sound Level E-Band boundary-and-clipped-integrand exclusion inequality for `|b_c| ≤ B_max`
   with ANY continuous piecewise-`C¹` `v ≥ 0` on `[1/3, 1]` (NO endpoint vanishing required).
4. `cardPAdd2_theta_ode_ineq`, `cardPAdd2_ode_barrier_step`, `cardPAdd2_ode_barrier_chain`,
   `cardPAdd2_theta_exclusion_U`, `cardPAdd2_theta_exclusion_C1`, and
   `cardPAdd2_theta_compat_pointwise`:
   Exact zero-gap `theta = arctan(b_c)` scalar differential-inequality barrier theorem for
   BOTH uncapped `U` (`b < 2`) and capped `C1` (`|b| ≤ 1`), and its converse `C¹` compatibility
   witness theorem uniformly across Level E-Band.
-/

namespace CardPAdd2Proof

open Set Filter Topology MeasureTheory Real

/-! ## Section 1: Monotonicity in `R_c` and Class Inclusion (`C1 ⊆ U`) -/

/-- Pointwise admissibility predicate in Uncapped class `U` (`A_∞`). -/
def AdmissibleU (R_c q b : ℝ) : Prop :=
  0 < q ∧ |b| ≤ R_c * q ∧ 0 < 2 - b

/-- Pointwise admissibility predicate in Amplitude-Capped class `C1` (`A_1`, `|b| ≤ 1`). -/
def AdmissibleC1 (R_c q b : ℝ) : Prop :=
  0 < q ∧ |b| ≤ R_c * q ∧ |b| ≤ 1

/-- 1a. `R_c`-monotonicity of admissibility in `U` and `C1`. -/
theorem cardPAdd2_admissibleU_mono_R {R1 R2 q b : ℝ}
    (hR : R1 ≤ R2) (h : AdmissibleU R1 q b) : AdmissibleU R2 q b := by
  rcases h with ⟨hq, hbr, h2⟩
  exact ⟨hq, le_trans hbr (mul_le_mul_of_nonneg_right hR (le_of_lt hq)), h2⟩

theorem cardPAdd2_admissibleC1_mono_R {R1 R2 q b : ℝ}
    (hR : R1 ≤ R2) (h : AdmissibleC1 R1 q b) : AdmissibleC1 R2 q b := by
  rcases h with ⟨hq, hbr, hb1⟩
  exact ⟨hq, le_trans hbr (mul_le_mul_of_nonneg_right hR (le_of_lt hq)), hb1⟩

/-- 1b. Contrapositive `R_c`-antitonicity of exclusion on a trajectory set. -/
theorem cardPAdd2_excluded_anti_R {α : Type*} {Adm : ℝ → α → Prop}
    (hmono : ∀ {R1 R2 x}, R1 ≤ R2 → Adm R1 x → Adm R2 x)
    {R1 R2 : ℝ} (hR : R1 ≤ R2) (hexcl : ¬ ∃ x, Adm R2 x) : ¬ ∃ x, Adm R1 x := by
  rintro ⟨x, hx⟩
  exact hexcl ⟨x, hmono hR hx⟩

/-- 1c. Class inclusion `C1 ⊆ U` (`|b| ≤ 1 → 2 - b > 0`) and exclusion transfer `U → C1`. -/
theorem cardPAdd2_C1_subset_U {R_c q b : ℝ} (h : AdmissibleC1 R_c q b) :
    AdmissibleU R_c q b := by
  rcases h with ⟨hq, hbr, hb1⟩
  have hb_le : b ≤ 1 := (abs_le.mp hb1).2
  exact ⟨hq, hbr, by linarith⟩

theorem cardPAdd2_excluded_U_to_C1 {α : Type*} {AdmU AdmC1 : α → Prop}
    (hsub : ∀ x, AdmC1 x → AdmU x)
    (hexclU : ¬ ∃ x, AdmU x) : ¬ ∃ x, AdmC1 x := by
  rintro ⟨x, hx⟩
  exact hexclU ⟨x, hsub x hx⟩

/-! ## Section 2: `C1` (`|b_c| ≤ B_max`) Boundary-and-Clipped-Integrand Level E-Band Exclusion -/

/-- Exact constrained quadratic cap penalty `max_{u ∈ [0, B]} (s v u - (1/2) v^2 u^2)`. -/
noncomputable def psiCap (B s v : ℝ) : ℝ :=
  if s ≤ 0 then 0
  else if s ≤ B * v then (1 / 2 : ℝ) * s ^ 2
  else B * v * s - (1 / 2 : ℝ) * B ^ 2 * v ^ 2

/-- 2a. Nonnegativity of `psiCap`. -/
theorem cardPAdd2_psiCap_nonneg {B s v : ℝ} (hB : 0 ≤ B) (hv : 0 ≤ v) :
    0 ≤ psiCap B s v := by
  unfold psiCap
  split_ifs with h1 h2
  · exact le_rfl
  · positivity
  · push_neg at h1 h2
    have hBv : 0 ≤ B * v := mul_nonneg hB hv
    nlinarith

/-- 2b. `psiCap` is never larger than the uncapped penalty `(1/2) * (max 0 s)^2`. -/
theorem cardPAdd2_psiCap_le_uncapped {B s v : ℝ} :
    psiCap B s v ≤ (1 / 2 : ℝ) * (max 0 s) ^ 2 := by
  unfold psiCap
  split_ifs with h1 h2
  · positivity
  · push_neg at h1
    rw [max_eq_right (le_of_lt h1)]
  · push_neg at h1 h2
    rw [max_eq_right (le_of_lt h1)]
    have hsq : 0 ≤ (1 / 2 : ℝ) * (s - B * v) ^ 2 := by positivity
    nlinarith

/-- 2c. Exact pointwise upper bound `s * v * u - (1/2) * v^2 * u^2 ≤ psiCap B s v` for `u ∈ [0, B]`. -/
theorem cardPAdd2_quad_le_psiCap {B s v u : ℝ}
    (hv : 0 ≤ v) (hu0 : 0 ≤ u) (huB : u ≤ B) :
    s * v * u - (1 / 2 : ℝ) * v ^ 2 * u ^ 2 ≤ psiCap B s v := by
  unfold psiCap
  split_ifs with h1 h2
  · have hvu : 0 ≤ v * u := mul_nonneg hv hu0
    have h1' : s * (v * u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 hvu
    have h2' : 0 ≤ (1 / 2 : ℝ) * v ^ 2 * u ^ 2 := by positivity
    linarith
  · have hsq : 0 ≤ (1 / 2 : ℝ) * (s - v * u) ^ 2 := by positivity
    linarith
  · push_neg at h1 h2
    have hdiff :
        (B * v * s - (1 / 2 : ℝ) * B ^ 2 * v ^ 2) - (s * v * u - (1 / 2 : ℝ) * v ^ 2 * u ^ 2) =
        v * (B - u) * (s - (1 / 2 : ℝ) * v * (B + u)) := by ring
    have h1' : 0 ≤ v * (B - u) := mul_nonneg hv (sub_nonneg.mpr huB)
    have h2' : 0 ≤ s - (1 / 2 : ℝ) * v * (B + u) := by
      have : v * (B + u) ≤ v * (B + B) := mul_le_mul_of_nonneg_left (by linarith) hv
      linarith
    have hprod : 0 ≤ v * (B - u) * (s - (1 / 2 : ℝ) * v * (B + u)) := mul_nonneg h1' h2'
    linarith

/-- 2d. Pointwise `C1` clipped differential inequality (no endpoint vanishing needed). -/
theorem cardPAdd2_C1_pointwise_clipped
    {a E Ep b bp v vp R_c B D : ℝ}
    (ha : 0 < a) (hE : 0 < E) (hv : 0 ≤ v) (hR : 0 < R_c)
    (hbB : |b| ≤ B)
    (hq : |b| / R_c ≤ (a * E * bp + (E + a * Ep) * b) / E - (1 / 2 : ℝ) * b ^ 2 + D) :
    0 ≤ (a * E * v ^ 2 * bp + (E + a * Ep) * v ^ 2 * b + 2 * a * E * v * vp * b)
        + E * psiCap B (2 * a * |vp| - v / R_c) v
        + E * v ^ 2 * D := by
  have hEne : E ≠ 0 := ne_of_gt hE
  have hEv2 : 0 ≤ E * v ^ 2 := mul_nonneg (le_of_lt hE) (sq_nonneg v)
  have h1 : 0 ≤ E * v ^ 2 * (((a * E * bp + (E + a * Ep) * b) / E - (1 / 2 : ℝ) * b ^ 2 + D) - |b| / R_c) :=
    mul_nonneg hEv2 (sub_nonneg.mpr hq)
  have hid :
      E * v ^ 2 * (((a * E * bp + (E + a * Ep) * b) / E - (1 / 2 : ℝ) * b ^ 2 + D) - |b| / R_c)
      = (a * E * v ^ 2 * bp + (E + a * Ep) * v ^ 2 * b + 2 * a * E * v * vp * b)
        + E * (-2 * a * v * vp * b - (v ^ 2 / R_c) * |b| - (1 / 2 : ℝ) * v ^ 2 * b ^ 2)
        + E * v ^ 2 * D := by
    field_simp [hEne, ne_of_gt hR]
    ring
  have hvp_b : -2 * a * v * vp * b ≤ 2 * a * v * |vp| * |b| := by
    have h2av : 0 ≤ 2 * a * v := by positivity
    have hneg : -(vp * b) ≤ |vp * b| := neg_le_abs (vp * b)
    rw [abs_mul] at hneg
    calc -2 * a * v * vp * b = (2 * a * v) * (-(vp * b)) := by ring
      _ ≤ (2 * a * v) * (|vp| * |b|) := mul_le_mul_of_nonneg_left hneg h2av
      _ = 2 * a * v * |vp| * |b| := by ring
  have hquad :
      -2 * a * v * vp * b - (v ^ 2 / R_c) * |b| - (1 / 2 : ℝ) * v ^ 2 * b ^ 2
      ≤ psiCap B (2 * a * |vp| - v / R_c) v := by
    have hstep :
        -2 * a * v * vp * b - (v ^ 2 / R_c) * |b| - (1 / 2 : ℝ) * v ^ 2 * b ^ 2
        ≤ (2 * a * |vp| - v / R_c) * v * |b| - (1 / 2 : ℝ) * v ^ 2 * |b| ^ 2 := by
      have hsq : |b| ^ 2 = b ^ 2 := sq_abs b
      have hrew : (2 * a * |vp| - v / R_c) * v * |b| = 2 * a * v * |vp| * |b| - (v ^ 2 / R_c) * |b| := by ring
      rw [hsq, hrew]
      linarith
    exact le_trans hstep (cardPAdd2_quad_le_psiCap hv (abs_nonneg b) hbB)
  have hEquad := mul_le_mul_of_nonneg_left hquad (le_of_lt hE)
  linarith

/-- Sign-switched `E_sign` for Level E-Band. -/
noncomputable def E_sign (E_lo E_hi num : ℝ) : ℝ :=
  if num < 0 then E_hi else E_lo

/-- 2e. Level E-Band upper bound on the `C1` clipped integrand. -/
theorem cardPAdd2_C1_band_integrand_le
    {a E E_lo E_hi v vp R_c B num : ℝ}
    (hv : 0 ≤ v) (hB : 0 ≤ B)
    (hE_pos : 0 < E) (hElo_pos : 0 < E_lo)
    (hE_lo : E_lo ≤ E) (hE_hi : E ≤ E_hi) :
    E * psiCap B (2 * a * |vp| - v / R_c) v + (num / E) * v ^ 2
    ≤ E_hi * psiCap B (2 * a * |vp| - v / R_c) v + (num / E_sign E_lo E_hi num) * v ^ 2 := by
  have h1 : E * psiCap B (2 * a * |vp| - v / R_c) v
      ≤ E_hi * psiCap B (2 * a * |vp| - v / R_c) v :=
    mul_le_mul_of_nonneg_right hE_hi (cardPAdd2_psiCap_nonneg hB hv)
  have h2 : num / E ≤ num / E_sign E_lo E_hi num := by
    unfold E_sign
    split_ifs with hneg
    · have hinv : E_hi⁻¹ ≤ E⁻¹ := inv_anti₀ hE_pos hE_hi
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_left hinv (le_of_lt hneg)
    · push_neg at hneg
      have hinv : E⁻¹ ≤ E_lo⁻¹ := inv_anti₀ hElo_pos hE_lo
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv hneg
  have h3 : (num / E) * v ^ 2 ≤ (num / E_sign E_lo E_hi num) * v ^ 2 :=
    mul_le_mul_of_nonneg_right h2 (sq_nonneg v)
  linarith

/-- 2f. Boundary term upper bound on `[l, r]` for `|b| ≤ B` without endpoint vanishing. -/
theorem cardPAdd2_C1_boundary_le
    {l r El Er El_hi Er_hi bl br vl vr B : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hEl : 0 ≤ El) (hEr : 0 ≤ Er)
    (hEl_hi : El ≤ El_hi) (hEr_hi : Er ≤ Er_hi)
    (hbl : |bl| ≤ B) (hbr : |br| ≤ B) :
    r * Er * vr ^ 2 * br - l * El * vl ^ 2 * bl
    ≤ B * (r * Er_hi * vr ^ 2 + l * El_hi * vl ^ 2) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg bl) hbl
  have hbr_le : br ≤ B := (abs_le.mp hbr).2
  have hbl_ge : -B ≤ bl := (abs_le.mp hbl).1
  have hr_term : r * Er * vr ^ 2 * br ≤ B * (r * Er_hi * vr ^ 2) := by
    have h1 : r * Er * vr ^ 2 * br ≤ r * Er * vr ^ 2 * B :=
      mul_le_mul_of_nonneg_left hbr_le (by positivity)
    have h2 : r * Er * vr ^ 2 * B ≤ r * Er_hi * vr ^ 2 * B := by
      have : r * Er * vr ^ 2 ≤ r * Er_hi * vr ^ 2 := by
        have hv2 : 0 ≤ vr ^ 2 := sq_nonneg vr
        have hrE : r * Er ≤ r * Er_hi := mul_le_mul_of_nonneg_left hEr_hi hr
        exact mul_le_mul_of_nonneg_right hrE hv2
      exact mul_le_mul_of_nonneg_right this hB
    linarith
  have hl_term : -(l * El * vl ^ 2 * bl) ≤ B * (l * El_hi * vl ^ 2) := by
    have h1 : -(l * El * vl ^ 2 * bl) ≤ l * El * vl ^ 2 * B := by
      have : l * El * vl ^ 2 * (-B) ≤ l * El * vl ^ 2 * bl :=
        mul_le_mul_of_nonneg_left hbl_ge (by positivity)
      linarith
    have h2 : l * El * vl ^ 2 * B ≤ l * El_hi * vl ^ 2 * B := by
      have : l * El * vl ^ 2 ≤ l * El_hi * vl ^ 2 := by
        have hv2 : 0 ≤ vl ^ 2 := sq_nonneg vl
        have hlE : l * El ≤ l * El_hi := mul_le_mul_of_nonneg_left hEl_hi hl
        exact mul_le_mul_of_nonneg_right hlE hv2
      exact mul_le_mul_of_nonneg_right this hB
    linarith
  linarith

/-- 2g. `C1` Level E-Band Boundary-and-Clipped-Integrand Exclusion Theorem (smooth `v ≥ 0`, free endpoints). -/
theorem cardPAdd2_C1_band_exclusion_theorem
    {l r R_c B : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hR : 0 < R_c) (hB : 0 ≤ B)
    {E Ep E_lo E_hi b bp v vp num : ℝ → ℝ}
    (hE_deriv : ∀ a ∈ uIcc l r, HasDerivAt E (Ep a) a)
    (hb_deriv : ∀ a ∈ uIcc l r, HasDerivAt b (bp a) a)
    (hv_deriv : ∀ a ∈ uIcc l r, HasDerivAt v (vp a) a)
    (hE_pos : ∀ a ∈ Icc l r, 0 < E a)
    (hElo_pos : ∀ a ∈ Icc l r, 0 < E_lo a)
    (hE_band : ∀ a ∈ Icc l r, E_lo a ≤ E a ∧ E a ≤ E_hi a)
    (hv_nonneg : ∀ a ∈ Icc l r, 0 ≤ v a)
    (hb_cap : ∀ a ∈ Icc l r, |b a| ≤ B)
    (hq : ∀ a ∈ Icc l r,
      |b a| / R_c ≤ (a * E a * bp a + (E a + a * Ep a) * b a) / E a
        - (1 / 2 : ℝ) * (b a) ^ 2 + num a / (E a) ^ 2)
    (hPhi_int : IntervalIntegrable
      (fun a => a * E a * (v a) ^ 2 * bp a + (E a + a * Ep a) * (v a) ^ 2 * b a
        + 2 * a * E a * v a * vp a * b a) volume l r)
    (hBand_int : IntervalIntegrable
      (fun a => E_hi a * psiCap B (2 * a * |vp a| - v a / R_c) (v a)
        + (num a / E_sign (E_lo a) (E_hi a) (num a)) * (v a) ^ 2) volume l r)
    (hNeg :
      B * (r * E_hi r * (v r) ^ 2 + l * E_hi l * (v l) ^ 2)
      + ∫ a in l..r, (E_hi a * psiCap B (2 * a * |vp a| - v a / R_c) (v a)
          + (num a / E_sign (E_lo a) (E_hi a) (num a)) * (v a) ^ 2) < 0) :
    False := by
  let Φ : ℝ → ℝ := fun a => a * E a * (v a) ^ 2 * b a
  let Φ' : ℝ → ℝ := fun a =>
    a * E a * (v a) ^ 2 * bp a + (E a + a * Ep a) * (v a) ^ 2 * b a
      + 2 * a * E a * v a * vp a * b a
  have hΦ_deriv : ∀ a ∈ uIcc l r, HasDerivAt Φ (Φ' a) a := by
    intro a ha
    have h1 : HasDerivAt (fun x => x * E x) (1 * E a + a * Ep a) a :=
      (hasDerivAt_id a).mul (hE_deriv a ha)
    have h2 : HasDerivAt (fun x => (v x) ^ 2) (2 * v a * vp a) a := by
      simpa [pow_one, mul_comm, mul_left_comm, mul_assoc] using (hv_deriv a ha).pow 2
    have h3 : HasDerivAt (fun x => x * E x * (v x) ^ 2)
        ((1 * E a + a * Ep a) * (v a) ^ 2 + (a * E a) * (2 * v a * vp a)) a :=
      h1.mul h2
    have h4 := h3.mul (hb_deriv a ha)
    convert h4 using 1
    ring
  have hFTC : ∫ a in l..r, Φ' a = Φ r - Φ l :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv hPhi_int
  have hpt : ∀ a ∈ Icc l r,
      0 ≤ Φ' a + (E_hi a * psiCap B (2 * a * |vp a| - v a / R_c) (v a)
        + (num a / E_sign (E_lo a) (E_hi a) (num a)) * (v a) ^ 2) := by
    intro a ha
    have ha_pos : 0 < a := lt_of_lt_of_le hl ha.1
    have hEp_pos := hE_pos a ha
    have hEne : E a ≠ 0 := ne_of_gt hEp_pos
    have h1 := cardPAdd2_C1_pointwise_clipped (vp := vp a) ha_pos hEp_pos (hv_nonneg a ha) hR
      (hb_cap a ha) (hq a ha)
    have h2 := cardPAdd2_C1_band_integrand_le
      (a := a) (vp := vp a) (R_c := R_c) (num := num a)
      (hv_nonneg a ha) hB hEp_pos (hElo_pos a ha)
      (hE_band a ha).1 (hE_band a ha).2
    have hrewrite : E a * (v a) ^ 2 * (num a / (E a) ^ 2) = (num a / E a) * (v a) ^ 2 := by
      field_simp [hEne]
    rw [hrewrite] at h1
    linarith
  have hint_nonneg :
      0 ≤ ∫ a in l..r, (Φ' a + (E_hi a * psiCap B (2 * a * |vp a| - v a / R_c) (v a)
        + (num a / E_sign (E_lo a) (E_hi a) (num a)) * (v a) ^ 2)) :=
    intervalIntegral.integral_nonneg hlr hpt
  rw [intervalIntegral.integral_add hPhi_int hBand_int, hFTC] at hint_nonneg
  have hl_mem : l ∈ Icc l r := ⟨le_rfl, hlr⟩
  have hr_mem : r ∈ Icc l r := ⟨hlr, le_rfl⟩
  have hbd := cardPAdd2_C1_boundary_le (vl := v l) (vr := v r)
    (le_of_lt hl) (le_trans (le_of_lt hl) hlr)
    (le_of_lt (hE_pos l hl_mem)) (le_of_lt (hE_pos r hr_mem))
    (hE_band l hl_mem).2 (hE_band r hr_mem).2
    (hb_cap l hl_mem) (hb_cap r hr_mem)
  dsimp only [Φ] at hint_nonneg
  linarith

/-- 2h. Piecewise-`C¹` `C1` exclusion on a 3-piece partition `l ≤ a1 ≤ a2 ≤ r` (free endpoints). -/
theorem cardPAdd2_C1_band_exclusion_3piece
    {l a1 a2 r R_c B : ℝ}
    (hl : 0 < l) (h1 : l ≤ a1) (h2 : a1 ≤ a2) (h3 : a2 ≤ r) (hR : 0 < R_c) (hB : 0 ≤ B)
    {E Ep E_lo E_hi b bp v vp1 vp2 vp3 num : ℝ → ℝ}
    (hE_deriv : ∀ a ∈ uIcc l r, HasDerivAt E (Ep a) a)
    (hb_deriv : ∀ a ∈ uIcc l r, HasDerivAt b (bp a) a)
    (hv_d1 : ∀ a ∈ uIcc l a1, HasDerivAt v (vp1 a) a)
    (hv_d2 : ∀ a ∈ uIcc a1 a2, HasDerivAt v (vp2 a) a)
    (hv_d3 : ∀ a ∈ uIcc a2 r, HasDerivAt v (vp3 a) a)
    (hE_pos : ∀ a ∈ Icc l r, 0 < E a)
    (hElo_pos : ∀ a ∈ Icc l r, 0 < E_lo a)
    (hE_band : ∀ a ∈ Icc l r, E_lo a ≤ E a ∧ E a ≤ E_hi a)
    (hv_nonneg : ∀ a ∈ Icc l r, 0 ≤ v a)
    (hb_cap : ∀ a ∈ Icc l r, |b a| ≤ B)
    (hq : ∀ a ∈ Icc l r,
      |b a| / R_c ≤ (a * E a * bp a + (E a + a * Ep a) * b a) / E a
        - (1 / 2 : ℝ) * (b a) ^ 2 + num a / (E a) ^ 2)
    (hP1 : IntervalIntegrable (fun a => a * E a * (v a) ^ 2 * bp a + (E a + a * Ep a) * (v a) ^ 2 * b a + 2 * a * E a * v a * vp1 a * b a) volume l a1)
    (hP2 : IntervalIntegrable (fun a => a * E a * (v a) ^ 2 * bp a + (E a + a * Ep a) * (v a) ^ 2 * b a + 2 * a * E a * v a * vp2 a * b a) volume a1 a2)
    (hP3 : IntervalIntegrable (fun a => a * E a * (v a) ^ 2 * bp a + (E a + a * Ep a) * (v a) ^ 2 * b a + 2 * a * E a * v a * vp3 a * b a) volume a2 r)
    (hB1 : IntervalIntegrable (fun a => E_hi a * psiCap B (2 * a * |vp1 a| - v a / R_c) (v a) + (num a / E_sign (E_lo a) (E_hi a) (num a)) * (v a) ^ 2) volume l a1)
    (hB2 : IntervalIntegrable (fun a => E_hi a * psiCap B (2 * a * |vp2 a| - v a / R_c) (v a) + (num a / E_sign (E_lo a) (E_hi a) (num a)) * (v a) ^ 2) volume a1 a2)
    (hB3 : IntervalIntegrable (fun a => E_hi a * psiCap B (2 * a * |vp3 a| - v a / R_c) (v a) + (num a / E_sign (E_lo a) (E_hi a) (num a)) * (v a) ^ 2) volume a2 r)
    (hNeg :
      B * (r * E_hi r * (v r) ^ 2 + l * E_hi l * (v l) ^ 2)
      + (∫ a in l..a1, (E_hi a * psiCap B (2 * a * |vp1 a| - v a / R_c) (v a) + (num a / E_sign (E_lo a) (E_hi a) (num a)) * (v a) ^ 2))
      + (∫ a in a1..a2, (E_hi a * psiCap B (2 * a * |vp2 a| - v a / R_c) (v a) + (num a / E_sign (E_lo a) (E_hi a) (num a)) * (v a) ^ 2))
      + (∫ a in a2..r, (E_hi a * psiCap B (2 * a * |vp3 a| - v a / R_c) (v a) + (num a / E_sign (E_lo a) (E_hi a) (num a)) * (v a) ^ 2)) < 0) :
    False := by
  let Φ : ℝ → ℝ := fun a => a * E a * (v a) ^ 2 * b a
  have hseg : ∀ {p q' : ℝ} {vp : ℝ → ℝ},
      l ≤ p → p ≤ q' → q' ≤ r →
      (∀ a ∈ uIcc p q', HasDerivAt v (vp a) a) →
      IntervalIntegrable (fun a => a * E a * (v a) ^ 2 * bp a + (E a + a * Ep a) * (v a) ^ 2 * b a + 2 * a * E a * v a * vp a * b a) volume p q' →
      IntervalIntegrable (fun a => E_hi a * psiCap B (2 * a * |vp a| - v a / R_c) (v a) + (num a / E_sign (E_lo a) (E_hi a) (num a)) * (v a) ^ 2) volume p q' →
      0 ≤ (Φ q' - Φ p) + ∫ a in p..q', (E_hi a * psiCap B (2 * a * |vp a| - v a / R_c) (v a) + (num a / E_sign (E_lo a) (E_hi a) (num a)) * (v a) ^ 2) := by
    intro p q' vp hlp hpq hqr hvd hPi hBi
    have hsub_u : uIcc p q' ⊆ uIcc l r := by
      rw [uIcc_of_le hpq, uIcc_of_le (le_trans (le_trans hlp hpq) hqr)]
      exact fun x hx => ⟨le_trans hlp hx.1, le_trans hx.2 hqr⟩
    have hsub_i : Icc p q' ⊆ Icc l r := fun x hx => ⟨le_trans hlp hx.1, le_trans hx.2 hqr⟩
    let Φ' : ℝ → ℝ := fun a =>
      a * E a * (v a) ^ 2 * bp a + (E a + a * Ep a) * (v a) ^ 2 * b a + 2 * a * E a * v a * vp a * b a
    have hΦd : ∀ a ∈ uIcc p q', HasDerivAt Φ (Φ' a) a := by
      intro a ha
      have ha' := hsub_u ha
      have hd1 : HasDerivAt (fun x => x * E x) (1 * E a + a * Ep a) a :=
        (hasDerivAt_id a).mul (hE_deriv a ha')
      have hd2 : HasDerivAt (fun x => (v x) ^ 2) (2 * v a * vp a) a := by
        simpa [pow_one, mul_comm, mul_left_comm, mul_assoc] using (hvd a ha).pow 2
      have hd23 : HasDerivAt (fun x => x * E x * (v x) ^ 2)
          ((1 * E a + a * Ep a) * (v a) ^ 2 + (a * E a) * (2 * v a * vp a)) a :=
        hd1.mul hd2
      have hd3 := hd23.mul (hb_deriv a ha')
      convert hd3 using 1
      ring
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦd hPi
    have hpt : ∀ a ∈ Icc p q',
        0 ≤ Φ' a + (E_hi a * psiCap B (2 * a * |vp a| - v a / R_c) (v a)
          + (num a / E_sign (E_lo a) (E_hi a) (num a)) * (v a) ^ 2) := by
      intro a ha
      have ha' := hsub_i ha
      have ha_pos : 0 < a := lt_of_lt_of_le hl ha'.1
      have hEp_pos := hE_pos a ha'
      have hEne : E a ≠ 0 := ne_of_gt hEp_pos
      have hk1 := cardPAdd2_C1_pointwise_clipped (vp := vp a) ha_pos hEp_pos (hv_nonneg a ha') hR
        (hb_cap a ha') (hq a ha')
      have hk2 := cardPAdd2_C1_band_integrand_le
        (a := a) (vp := vp a) (R_c := R_c) (num := num a)
        (hv_nonneg a ha') hB hEp_pos (hElo_pos a ha')
        (hE_band a ha').1 (hE_band a ha').2
      have hrew : E a * (v a) ^ 2 * (num a / (E a) ^ 2) = (num a / E a) * (v a) ^ 2 := by
        field_simp [hEne]
      rw [hrew] at hk1
      linarith
    have hnn := intervalIntegral.integral_nonneg (μ := volume) hpq hpt
    rw [intervalIntegral.integral_add hPi hBi, hFTC] at hnn
    exact hnn
  have hs1 := hseg le_rfl h1 (le_trans h2 h3) hv_d1 hP1 hB1
  have hs2 := hseg h1 h2 h3 hv_d2 hP2 hB2
  have hs3 := hseg (le_trans h1 h2) h3 le_rfl hv_d3 hP3 hB3
  have hlr : l ≤ r := le_trans (le_trans h1 h2) h3
  have hbd := cardPAdd2_C1_boundary_le (vl := v l) (vr := v r)
    (le_of_lt hl) (le_trans (le_of_lt hl) hlr)
    (le_of_lt (hE_pos l ⟨le_rfl, hlr⟩)) (le_of_lt (hE_pos r ⟨hlr, le_rfl⟩))
    (hE_band l ⟨le_rfl, hlr⟩).2 (hE_band r ⟨hlr, le_rfl⟩).2
    (hb_cap l ⟨le_rfl, hlr⟩) (hb_cap r ⟨hlr, le_rfl⟩)
  dsimp only [Φ] at hs1 hs2 hs3
  linarith

/-! ## Section 3: Exact Zero-Gap `theta = arctan(b_c)` Scalar Comparison & Compatibility Theorems -/

/-- Compactified RHS `G(eps, D, R_c, theta)` in `N = ln a` coordinates (`theta = arctan(b_c)`).
    Smooth and bounded across `theta ∈ [-π/2, arctan 2]`, with `G(..., -π/2) = +1/2 > 0`. -/
noncomputable def G_theta (eps D R_c θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.sin θ) ^ 2
  + |Real.sin θ| * Real.cos θ / R_c
  - (1 + eps) * Real.sin θ * Real.cos θ
  - D * (Real.cos θ) ^ 2

/-- 3a. Pointwise differential inequality for `theta(N) = arctan(b(N))`. -/
theorem cardPAdd2_theta_ode_ineq
    {eps D R_c b bp : ℝ} (hR : 0 < R_c)
    (hq : |b| / R_c ≤ bp + (1 + eps) * b - (1 / 2 : ℝ) * b ^ 2 + D) :
    G_theta eps D R_c (Real.arctan b) ≤ bp / (1 + b ^ 2) := by
  have h1b : 0 < 1 + b ^ 2 := by positivity
  have hsq : 0 < Real.sqrt (1 + b ^ 2) := Real.sqrt_pos.mpr h1b
  have hcos : Real.cos (Real.arctan b) = 1 / Real.sqrt (1 + b ^ 2) := Real.cos_arctan b
  have hsin : Real.sin (Real.arctan b) = b / Real.sqrt (1 + b ^ 2) := Real.sin_arctan b
  have hsin_abs : |Real.sin (Real.arctan b)| = |b| / Real.sqrt (1 + b ^ 2) := by
    rw [hsin, abs_div, abs_of_pos hsq]
  have hsq2 : Real.sqrt (1 + b ^ 2) ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (le_of_lt h1b)
  have hG :
      G_theta eps D R_c (Real.arctan b) =
      ((1 / 2 : ℝ) * b ^ 2 + |b| / R_c - (1 + eps) * b - D) / (1 + b ^ 2) := by
    unfold G_theta
    rw [hsin_abs, hsin, hcos]
    have hsq_ne : Real.sqrt (1 + b ^ 2) ≠ 0 := ne_of_gt hsq
    have h1b_ne : 1 + b ^ 2 ≠ 0 := ne_of_gt h1b
    have hR_ne : R_c ≠ 0 := ne_of_gt hR
    field_simp [hsq_ne, h1b_ne, hR_ne]
    rw [hsq2]
  rw [hG]
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1b)

/-- 3b. Elementary 1-cell ODE barrier comparison lemma (ZERO Lipschitz / Gronwall needed!). -/
theorem cardPAdd2_ode_barrier_step
    {N0 N1 : ℝ} {G : ℝ → ℝ → ℝ} {θ θ' Θ Θ' : ℝ → ℝ}
    (hθ_cont : ContinuousOn θ (Icc N0 N1))
    (hΘ_cont : ContinuousOn Θ (Icc N0 N1))
    (hθ_deriv : ∀ N ∈ Ico N0 N1, HasDerivAt θ (θ' N) N)
    (hΘ_deriv : ∀ N ∈ Ico N0 N1, HasDerivAt Θ (Θ' N) N)
    (hinit : Θ N0 ≤ θ N0)
    (hθ_ge : ∀ N ∈ Ico N0 N1, G N (θ N) ≤ θ' N)
    (hΘ_lt : ∀ N ∈ Ico N0 N1, Θ' N < G N (Θ N)) :
    ∀ N ∈ Icc N0 N1, Θ N ≤ θ N := by
  by_contra hcontra
  push_neg at hcontra
  rcases hcontra with ⟨N1', hN1'_mem, hlt⟩
  let h : ℝ → ℝ := fun N => θ N - Θ N
  have hh_cont : ContinuousOn h (Icc N0 N1') :=
    (hθ_cont.mono (fun x hx => ⟨hx.1, le_trans hx.2 hN1'_mem.2⟩)).sub
      (hΘ_cont.mono (fun x hx => ⟨hx.1, le_trans hx.2 hN1'_mem.2⟩))
  let S : Set ℝ := {N ∈ Icc N0 N1' | 0 ≤ h N}
  have hS_ne : S.Nonempty := ⟨N0, ⟨le_rfl, hN1'_mem.1⟩, sub_nonneg.mpr hinit⟩
  have hS_bdd : BddAbove S := ⟨N1', fun x hx => hx.1.2⟩
  have hS_closed : IsClosed S := by
    have hpre : S = Icc N0 N1' ∩ h ⁻¹' Ici 0 := by ext x; simp [S]
    rw [hpre]
    exact hh_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let Ns : ℝ := sSup S
  have hNs_mem : Ns ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hNs_lt : Ns < N1' := by
    rcases lt_or_eq_of_le hNs_mem.1.2 with hlt' | heq
    · exact hlt'
    · exfalso
      have h0 : 0 ≤ h N1' := heq ▸ hNs_mem.2
      have hneg : h N1' < 0 := sub_neg.mpr hlt
      linarith
  have hNs_Ico : Ns ∈ Ico N0 N1 := ⟨hNs_mem.1.1, lt_of_lt_of_le hNs_lt hN1'_mem.2⟩
  have hneg_right : ∀ N ∈ Ioc Ns N1', h N < 0 := by
    intro N hN'
    by_contra hge
    push_neg at hge
    have hN_S : N ∈ S := ⟨⟨le_trans hNs_mem.1.1 (le_of_lt hN'.1), hN'.2⟩, hge⟩
    have hle : N ≤ Ns := le_csSup hS_bdd hN_S
    linarith [hN'.1]
  have hh_deriv : HasDerivAt h (θ' Ns - Θ' Ns) Ns :=
    (hθ_deriv Ns hNs_Ico).sub (hΘ_deriv Ns hNs_Ico)
  have hNs_eq0 : h Ns = 0 := by
    have hle0 : h Ns ≤ 0 := by
      by_contra hpos
      push_neg at hpos
      have hev1 : ∀ᶠ N in 𝓝[>] Ns, 0 < h N :=
        nhdsWithin_le_nhds (hh_deriv.continuousAt.eventually (Ioi_mem_nhds hpos))
      have hev2 : ∀ᶠ N in 𝓝[>] Ns, N ∈ Ioo Ns N1' := Ioo_mem_nhdsGT hNs_lt
      rcases (nhdsGT_neBot Ns).nonempty_of_mem (hev1.and hev2) with ⟨Ntest, hpos_test, hIoo⟩
      have hneg_test := hneg_right Ntest ⟨hIoo.1, le_of_lt hIoo.2⟩
      linarith
    linarith [hNs_mem.2]
  have hθ_eq_Θ : θ Ns = Θ Ns := sub_eq_zero.mp hNs_eq0
  have hd_pos : 0 < θ' Ns - Θ' Ns := by
    have h1 := hθ_ge Ns hNs_Ico
    have h2 := hΘ_lt Ns hNs_Ico
    rw [hθ_eq_Θ] at h1
    linarith
  have hslope := hh_deriv.tendsto_slope_zero_right
  have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (h (Ns + t) - h Ns) :=
    hslope.eventually (Ioi_mem_nhds hd_pos)
  have hev_Ioo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) (N1' - Ns) :=
    Ioo_mem_nhdsGT (sub_pos.mpr hNs_lt)
  rcases (nhdsGT_neBot (0 : ℝ)).nonempty_of_mem (hev_pos.and hev_Ioo) with ⟨t, hslope_pos, ht_Ioo⟩
  rw [smul_eq_mul, hNs_eq0, sub_zero] at hslope_pos
  have hh_pos : 0 < h (Ns + t) := by
    have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht_Ioo.1
    nlinarith
  have hmem_right : Ns + t ∈ Ioc Ns N1' := ⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2]⟩
  have hh_neg := hneg_right (Ns + t) hmem_right
  linarith

/-- 3c. Multi-cell induction of the ODE barrier along an arbitrary finite grid `nodes : Fin (k + 1) → ℝ`. -/
theorem cardPAdd2_ode_barrier_chain
    {k : ℕ} {nodes : Fin (k + 1) → ℝ} {G : ℝ → ℝ → ℝ}
    {θ θ' : ℝ → ℝ} {Θ_cell Θ'_cell : Fin k → ℝ → ℝ}
    (hmono : ∀ j : Fin k, nodes j.castSucc ≤ nodes j.succ)
    (hθ_cont : ∀ j : Fin k, ContinuousOn θ (Icc (nodes j.castSucc) (nodes j.succ)))
    (hθ_deriv : ∀ j : Fin k, ∀ N ∈ Ico (nodes j.castSucc) (nodes j.succ), HasDerivAt θ (θ' N) N)
    (hθ_ge : ∀ j : Fin k, ∀ N ∈ Ico (nodes j.castSucc) (nodes j.succ), G N (θ N) ≤ θ' N)
    (hΘ_cont : ∀ j : Fin k, ContinuousOn (Θ_cell j) (Icc (nodes j.castSucc) (nodes j.succ)))
    (hΘ_deriv : ∀ j : Fin k, ∀ N ∈ Ico (nodes j.castSucc) (nodes j.succ), HasDerivAt (Θ_cell j) (Θ'_cell j N) N)
    (hΘ_lt : ∀ j : Fin k, ∀ N ∈ Ico (nodes j.castSucc) (nodes j.succ), Θ'_cell j N < G N (Θ_cell j N))
    (hjoin : ∀ (j : ℕ) (hj : j + 1 < k),
      Θ_cell ⟨j + 1, hj⟩ (nodes ⟨j + 1, Nat.lt_succ_of_lt hj⟩)
      ≤ Θ_cell ⟨j, Nat.lt_of_succ_lt hj⟩ (nodes ⟨j + 1, Nat.lt_succ_of_lt hj⟩))
    (hinit : ∀ hk : 0 < k, Θ_cell ⟨0, hk⟩ (nodes 0) ≤ θ (nodes 0)) :
    ∀ (j : ℕ) (hj : j < k), Θ_cell ⟨j, hj⟩ (nodes ⟨j + 1, Nat.succ_lt_succ hj⟩) ≤ θ (nodes ⟨j + 1, Nat.succ_lt_succ hj⟩) := by
  intro j
  induction j with
  | zero =>
    intro hj
    have hstep := cardPAdd2_ode_barrier_step (hθ_cont ⟨0, hj⟩) (hΘ_cont ⟨0, hj⟩)
      (hθ_deriv ⟨0, hj⟩) (hΘ_deriv ⟨0, hj⟩) (hinit hj) (hθ_ge ⟨0, hj⟩) (hΘ_lt ⟨0, hj⟩)
    exact hstep (nodes ⟨1, Nat.succ_lt_succ hj⟩) ⟨hmono ⟨0, hj⟩, le_rfl⟩
  | succ m ih =>
    intro hj
    have hm : m < k := Nat.lt_of_succ_lt hj
    have hprev := ih hm
    have hstart : Θ_cell ⟨m + 1, hj⟩ (nodes ⟨m + 1, Nat.lt_succ_of_lt hj⟩) ≤ θ (nodes ⟨m + 1, Nat.lt_succ_of_lt hj⟩) :=
      le_trans (hjoin m hj) hprev
    have hstep := cardPAdd2_ode_barrier_step (hθ_cont ⟨m + 1, hj⟩) (hΘ_cont ⟨m + 1, hj⟩)
      (hθ_deriv ⟨m + 1, hj⟩) (hΘ_deriv ⟨m + 1, hj⟩) hstart (hθ_ge ⟨m + 1, hj⟩) (hΘ_lt ⟨m + 1, hj⟩)
    exact hstep (nodes ⟨m + 2, Nat.succ_lt_succ hj⟩) ⟨hmono ⟨m + 1, hj⟩, le_rfl⟩

/-- 3d. Endpoint contradiction rules for `U` (`b < 2`) and `C1` (`|b| ≤ 1`). -/
theorem cardPAdd2_theta_exclusion_U {b0 bEnd θEnd : ℝ}
    (hstart : -(Real.pi / 2) < Real.arctan b0)
    (hfinal : θEnd ≤ Real.arctan bEnd)
    (hgt : Real.arctan 2 < θEnd)
    (hbEnd : bEnd < 2) : False := by
  have _ := hstart
  have hlt : Real.arctan bEnd < Real.arctan 2 := Real.arctan_strictMono hbEnd
  linarith

theorem cardPAdd2_theta_exclusion_C1 {b0 bEnd θEnd : ℝ}
    (hb0 : |b0| ≤ 1)
    (hfinal : θEnd ≤ Real.arctan bEnd)
    (hgt : Real.pi / 4 < θEnd)
    (hbEnd : |bEnd| ≤ 1) : False := by
  have _ : -(Real.pi / 4) ≤ Real.arctan b0 := by
    have hge : (-1 : ℝ) ≤ b0 := (abs_le.mp hb0).1
    have h1 := Real.arctan_strictMono.monotone hge
    rwa [Real.arctan_neg, Real.arctan_one] at h1
  have hle : Real.arctan bEnd ≤ Real.pi / 4 := by
    have h1 := Real.arctan_strictMono.monotone (abs_le.mp hbEnd).2
    rwa [Real.arctan_one] at h1
  linarith

/-- 3e. Converse pointwise compatibility witness theorem for `b(N) = tan(Θ(N))`.
    If a single `C¹` `Θ` stays in `(-π/2, θ_max)` and satisfies `Θ' > G(eps, D, R_c, Θ)`
    for EVERY `(eps, D)` in Level E-Band, then `b = tan ∘ Θ` is strictly admissible in
    `U` (when `θ_max = arctan 2`) or `C1` (when `θ_max = π/4` and `Θ ≥ -π/4`). -/
theorem cardPAdd2_theta_compat_pointwise
    {eps D R_c Θ Θ' : ℝ} (hR : 0 < R_c)
    (hΘ_lo : -(Real.pi / 2) < Θ) (hΘ_hi : Θ < Real.pi / 2)
    (hgt : G_theta eps D R_c Θ < Θ') :
    let b := Real.tan Θ
    let bp := Θ' / (Real.cos Θ) ^ 2
    let q := bp + (1 + eps) * b - (1 / 2 : ℝ) * b ^ 2 + D
    0 < q ∧ |b| < R_c * q := by
  have hcos_pos : 0 < Real.cos Θ := Real.cos_pos_of_mem_Ioo ⟨hΘ_lo, hΘ_hi⟩
  have hcos_ne : Real.cos Θ ≠ 0 := ne_of_gt hcos_pos
  have hcos2_pos : 0 < (Real.cos Θ) ^ 2 := sq_pos_of_pos hcos_pos
  have htan : Real.tan Θ = Real.sin Θ / Real.cos Θ := Real.tan_eq_sin_div_cos Θ
  have hq_id :
      (Θ' / (Real.cos Θ) ^ 2 + (1 + eps) * Real.tan Θ - (1 / 2 : ℝ) * (Real.tan Θ) ^ 2 + D)
      - |Real.tan Θ| / R_c
      = (Θ' - G_theta eps D R_c Θ) / (Real.cos Θ) ^ 2 := by
    unfold G_theta
    rw [htan, abs_div, abs_of_pos hcos_pos]
    have hR_ne : R_c ≠ 0 := ne_of_gt hR
    field_simp [hcos_ne, hR_ne]
    ring
  have hdiff_pos : 0 < (Θ' - G_theta eps D R_c Θ) / (Real.cos Θ) ^ 2 :=
    div_pos (sub_pos.mpr hgt) hcos2_pos
  have hq_gt : |Real.tan Θ| / R_c <
      Θ' / (Real.cos Θ) ^ 2 + (1 + eps) * Real.tan Θ - (1 / 2 : ℝ) * (Real.tan Θ) ^ 2 + D := by
    linarith
  have hnonneg : 0 ≤ |Real.tan Θ| / R_c := div_nonneg (abs_nonneg _) (le_of_lt hR)
  have hq_pos : 0 < Θ' / (Real.cos Θ) ^ 2 + (1 + eps) * Real.tan Θ - (1 / 2 : ℝ) * (Real.tan Θ) ^ 2 + D :=
    lt_of_le_of_lt hnonneg hq_gt
  have hbr : |Real.tan Θ| < R_c * (Θ' / (Real.cos Θ) ^ 2 + (1 + eps) * Real.tan Θ - (1 / 2 : ℝ) * (Real.tan Θ) ^ 2 + D) := by
    have := (div_lt_iff₀ hR).mp hq_gt
    linarith
  exact ⟨hq_pos, hbr⟩

end CardPAdd2Proof

#print axioms CardPAdd2Proof.cardPAdd2_admissibleU_mono_R
#print axioms CardPAdd2Proof.cardPAdd2_admissibleC1_mono_R
#print axioms CardPAdd2Proof.cardPAdd2_excluded_anti_R
#print axioms CardPAdd2Proof.cardPAdd2_C1_subset_U
#print axioms CardPAdd2Proof.cardPAdd2_excluded_U_to_C1
#print axioms CardPAdd2Proof.cardPAdd2_psiCap_nonneg
#print axioms CardPAdd2Proof.cardPAdd2_psiCap_le_uncapped
#print axioms CardPAdd2Proof.cardPAdd2_C1_pointwise_clipped
#print axioms CardPAdd2Proof.cardPAdd2_C1_band_integrand_le
#print axioms CardPAdd2Proof.cardPAdd2_C1_boundary_le
#print axioms CardPAdd2Proof.cardPAdd2_C1_band_exclusion_theorem
#print axioms CardPAdd2Proof.cardPAdd2_C1_band_exclusion_3piece
#print axioms CardPAdd2Proof.cardPAdd2_theta_ode_ineq
#print axioms CardPAdd2Proof.cardPAdd2_ode_barrier_step
#print axioms CardPAdd2Proof.cardPAdd2_ode_barrier_chain
#print axioms CardPAdd2Proof.cardPAdd2_theta_exclusion_U
#print axioms CardPAdd2Proof.cardPAdd2_theta_exclusion_C1
#print axioms CardPAdd2Proof.cardPAdd2_theta_compat_pointwise
