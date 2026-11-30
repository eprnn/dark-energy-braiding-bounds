import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Earlier-Window Extension & Idealized Matter-Tail Asymptotic Proofs (`EarlierWindowProof.lean`)

Formalized in Lean 4.24.0 (`--trust=0 -DwarningAsError=true`, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`):

1. Restriction-monotonicity between an inner window `[N1, 0]` (e.g., `z ∈ [0, 2]`, `N1 = -ln 3`)
   and an extended window `[N0, 0]` (e.g., `z ∈ [0, 4]`, `N0 = -ln 5`, `N0 ≤ N1 ≤ 0`):
   - `ew_extension_witness_restriction_{U,C1}`: outer witness restricts to inner witness.
   - `ew_restriction_exclusion_transfer_{U,C1}`: inner exclusion transfers to outer exclusion.
2. Ratio monotonicity (`ew_ratio_monotonicity_U`) and class inclusion `C1 ⊂ U`
   (`ew_class_inclusion`) on any interval `[N0, 0]`.
   Note on strict vs. weak caps: the admissibility predicates below impose the strict differential
   inequality `b' + (1 + eps) b - b^2/2 + D > |b| / R` (`b < 2` for `U`, `|b| ≤ 1` for `C1`),
   whereas the idealized asymptotic tail necessity lemmas use the weaker `≥` inequality; the
   sharp converse constructs an explicit `C¹` profile satisfying the strict inequality.
3. Nonnegative-weight paired-switch accounting (`ew_paired_switch_bound`):
   an algebraic division lemma for nonnegative real weights; it does **not** by itself establish
   physical row joins or chain membership, which are audited separately on the serialized row tables.
4. Idealized constant-drift infinite-past phantom tail (`(-∞, N_*]`):
   - `ew_tail_no_negative_profile`: backward Riccati blowup forces `b(N) ≥ 0` on `(-∞, N_*]`
     when `|σ| ≤ 1/R`.
   - `ew_tail_ratio_floor`: exact necessity `R > 1 / (p - σ)` for any `C¹` past tail with constant
     drift `σ = -(1 + ε)` and exponential phantom forcing `c exp(p N)`.
   - `ew_tail_matter_era_floor`: pure-matter specialization (`σ = 1/2`): `R > 1 / (p - 1/2)` for
     all `p ≥ 1` and all `R > 0` (no upper cap on `R`).
   - `ew_tail_sharp_converse`: explicit `C¹` witness `b(N) = A exp(p N)` attaining any
     `R > 1 / (p - σ)` on a sufficiently early half-line `(-∞, N_cap]`.

**Scope qualification for Section 4:** The asymptotic theorems hold for an idealized constant-drift
(`σ = const`, specifically `σ = 1/2` pure matter) exponential phantom tail on an early half-line
`(-∞, N_*]`. They do **not** automatically assert global continuation to today (`N = 0`) and do
**not** hold at the strict endpoint `R = 1/(p - 1/2)` under arbitrary non-integrable variable drift
`σ(N) → 1/2` (for example `σ(N) = 1/2 + 2/N` for `N < 0` admits `b(N) = -2 N exp(p N)` at
`1/R = p - 1/2` on a sufficiently early half-line). Treat `R_crit(∞) = 1 / (p - 1/2)` as an exact
idealized matter-tail theorem and a qualitative guide for realistic evolving backgrounds.
-/

namespace EarlierWindow

/-- Class `U` (`b < 2`) or `C1` (`|b| ≤ 1`) admissibility on `[N0, 0]` for background `(eps, D)`
    and ratio cap `R > 0`. -/
def AdmissibleU (eps D : ℝ → ℝ) (N0 R : ℝ) (b b' : ℝ → ℝ) : Prop :=
  ∀ N, N0 ≤ N → N ≤ 0 →
    HasDerivAt b (b' N) N ∧
    b N < 2 ∧
    b' N + (1 + eps N) * b N - (1 / 2 : ℝ) * (b N) ^ 2 + D N > |b N| / R

def AdmissibleC1 (eps D : ℝ → ℝ) (N0 R : ℝ) (b b' : ℝ → ℝ) : Prop :=
  ∀ N, N0 ≤ N → N ≤ 0 →
    HasDerivAt b (b' N) N ∧
    |b N| ≤ 1 ∧
    b' N + (1 + eps N) * b N - (1 / 2 : ℝ) * (b N) ^ 2 + D N > |b N| / R

/-- 1a. Any outer-window `U` witness on `[N0, 0]` restricts to an inner-window `U` witness on `[N1, 0]`. -/
theorem ew_extension_witness_restriction_U
    (eps D : ℝ → ℝ) {N0 N1 R : ℝ} (hN : N0 ≤ N1)
    {b b' : ℝ → ℝ} (h : AdmissibleU eps D N0 R b b') :
    AdmissibleU eps D N1 R b b' := by
  intro N hN1 hN0
  exact h N (le_trans hN hN1) hN0

/-- 1b. Any outer-window `C1` witness on `[N0, 0]` restricts to an inner-window `C1` witness on `[N1, 0]`. -/
theorem ew_extension_witness_restriction_C1
    (eps D : ℝ → ℝ) {N0 N1 R : ℝ} (hN : N0 ≤ N1)
    {b b' : ℝ → ℝ} (h : AdmissibleC1 eps D N0 R b b') :
    AdmissibleC1 eps D N1 R b b' := by
  intro N hN1 hN0
  exact h N (le_trans hN hN1) hN0

/-- 2a. Inner-window `U` exclusion transfers to every extended window `[N0, 0]` (`N0 ≤ N1`). -/
theorem ew_restriction_exclusion_transfer_U
    (eps D : ℝ → ℝ) {N0 N1 R : ℝ} (hN : N0 ≤ N1)
    (hexcl : ¬ ∃ b b', AdmissibleU eps D N1 R b b') :
    ¬ ∃ b b', AdmissibleU eps D N0 R b b' := by
  rintro ⟨b, b', hb⟩
  exact hexcl ⟨b, b', ew_extension_witness_restriction_U eps D hN hb⟩

/-- 2b. Inner-window `C1` exclusion transfers to every extended window `[N0, 0]` (`N0 ≤ N1`). -/
theorem ew_restriction_exclusion_transfer_C1
    (eps D : ℝ → ℝ) {N0 N1 R : ℝ} (hN : N0 ≤ N1)
    (hexcl : ¬ ∃ b b', AdmissibleC1 eps D N1 R b b') :
    ¬ ∃ b b', AdmissibleC1 eps D N0 R b b' := by
  rintro ⟨b, b', hb⟩
  exact hexcl ⟨b, b', ew_extension_witness_restriction_C1 eps D hN hb⟩

/-- 3. Ratio monotonicity on any interval `[N0, 0]`: `0 < R1 ≤ R2` implies admissibility at `R1`
    implies admissibility at `R2` (both `U` and `C1`). -/
theorem ew_ratio_monotonicity_U
    (eps D : ℝ → ℝ) {N0 R1 R2 : ℝ} (hR1 : 0 < R1) (hR : R1 ≤ R2)
    {b b' : ℝ → ℝ} (h : AdmissibleU eps D N0 R1 b b') :
    AdmissibleU eps D N0 R2 b b' := by
  intro N h1 h2
  rcases h N h1 h2 with ⟨hd, hlt, hq⟩
  refine ⟨hd, hlt, ?_⟩
  have hdiv : |b N| / R2 ≤ |b N| / R1 :=
    div_le_div_of_nonneg_left (abs_nonneg _) hR1 hR
  linarith

theorem ew_class_inclusion
    (eps D : ℝ → ℝ) {N0 R : ℝ} {b b' : ℝ → ℝ}
    (h : AdmissibleC1 eps D N0 R b b') :
    AdmissibleU eps D N0 R b b' := by
  intro N h1 h2
  rcases h N h1 h2 with ⟨hd, habs, hq⟩
  refine ⟨hd, ?_, hq⟩
  have hb1 : b N ≤ 1 := (abs_le.mp habs).2
  linarith

/-- 4. Exact nonnegative-weight paired-switch accounting on fixed denominator `W > 0`:
    if `S` is the certified weight switching from `z≤2` compatible (`C2`) to `z≤4` excluded (`E4`),
    and `U_pair` is the remaining possibly-switching weight (`S + U_pair ≤ C2`, `S + U_pair ≤ W - C4 - E2`),
    then `S / W ≤ (S + U_pair) / W ≤ 1`. -/
theorem ew_paired_switch_bound
    {W S C2 E4 U_rem : ℝ}
    (hW : 0 < W) (hS : 0 ≤ S) (hU : 0 ≤ U_rem)
    (hC2 : S + U_rem ≤ C2) (hC2W : C2 ≤ W) (hE4 : S ≤ E4) :
    0 ≤ S / W ∧ S / W ≤ (S + U_rem) / W ∧ (S + U_rem) / W ≤ 1 ∧ S / W ≤ E4 / W := by
  refine ⟨div_nonneg hS hW.le, ?_, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith) hW.le
  · rw [div_le_one hW]
    linarith
  · exact div_le_div_of_nonneg_right hE4 hW.le

/-- 5a. Idealized infinite-past non-negativity lemma:
    If `1/R ≥ |σ|` (e.g. matter era `σ = 1/2` with `R ≤ 2`) and `b` satisfies the phantom-tail
    inequality on `(-∞, N_*]`, then `b(N) ≥ 0` for every `N ≤ N_*` (any negative point triggers
    finite-time backward Riccati blowup to `-∞`). -/
theorem ew_tail_no_negative_profile
    {σ p c R N_star : ℝ} {b b' : ℝ → ℝ}
    (hc : 0 < c) (hRσ : |σ| ≤ 1 / R)
    (hderiv : ∀ N ≤ N_star, HasDerivAt b (b' N) N)
    (hineq : ∀ N ≤ N_star,
      b' N ≥ (1 / 2 : ℝ) * (b N) ^ 2 + σ * b N + |b N| / R + c * Real.exp (p * N)) :
    ∀ N ≤ N_star, 0 ≤ b N := by
  -- Step 1: Show `b' N > (1/2) * (b N)^2` everywhere on `(-∞, N_star]`.
  have hquad : ∀ N ≤ N_star, (1 / 2 : ℝ) * (b N) ^ 2 < b' N := by
    intro N hN
    have h1 := hineq N hN
    have h2 : 0 ≤ σ * b N + |b N| / R := by
      have hsb : -(|σ| * |b N|) ≤ σ * b N := by
        have := neg_abs_le (σ * b N)
        rwa [abs_mul] at this
      have hmul : |σ| * |b N| ≤ (1 / R) * |b N| :=
        mul_le_mul_of_nonneg_right hRσ (abs_nonneg _)
      have hdiv : (1 / R) * |b N| = |b N| / R := by ring
      linarith
    have hexp : 0 < c * Real.exp (p * N) := mul_pos hc (Real.exp_pos _)
    linarith
  have hpos : ∀ N ≤ N_star, 0 < b' N := by
    intro N hN
    have hq := hquad N hN
    have hsq : 0 ≤ (1 / 2 : ℝ) * (b N) ^ 2 := by positivity
    linarith
  -- Step 2: Suppose for contradiction `b N1 < 0` for some `N1 ≤ N_star`.
  intro N1 hN1
  by_contra hlt
  push_neg at hlt
  -- Since `b' > 0` on `(-∞, N1]`, `b` is strictly monotone on `(-∞, N1]`, hence `b x ≤ b N1 < 0` for all `x ≤ N1`.
  have hneg_all : ∀ x ≤ N1, b x ≤ b N1 := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hxl
    · exact le_rfl
    · have hcont : ContinuousOn b (Set.Icc x N1) := fun y hy =>
        (hderiv y (le_trans hy.2 hN1)).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ b (Set.Ioo x N1) := fun y hy =>
        (hderiv y (le_trans hy.2.le hN1)).differentiableAt.differentiableWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope b b' hxl hcont
        (fun y hy => hderiv y (le_trans hy.2.le hN1))
      have hbp : 0 < b' ξ := hpos ξ (le_trans hξ.2.le hN1)
      rw [hslope, div_pos_iff_of_pos_right (sub_pos.mpr hxl)] at hbp
      linarith
  -- Step 3: Apply MVT to `f(x) = -1 / b(x)` on `[N0, N1]` with `N0 = N1 - 2 / (-b N1) - 1`.
  set N0 : ℝ := N1 - 2 / (-b N1) - 1
  have hN0_lt : N0 < N1 := by
    have hpos_den : 0 < -b N1 := by linarith
    have hfrac : 0 < 2 / (-b N1) := div_pos two_pos hpos_den
    dsimp [N0]
    linarith
  have hf_deriv : ∀ x ∈ Set.Icc N0 N1,
      HasDerivAt (fun t => -(b t)⁻¹) (b' x / (b x) ^ 2) x := by
    intro x hx
    have hbx : b x < 0 := lt_of_le_of_lt (hneg_all x hx.2) hlt
    have hne : b x ≠ 0 := ne_of_lt hbx
    have hinv := (hderiv x (le_trans hx.2 hN1)).inv hne
    have hneg := hinv.neg
    convert hneg using 1
    ring
  have hf_cont : ContinuousOn (fun t => -(b t)⁻¹) (Set.Icc N0 N1) := fun x hx =>
    (hf_deriv x hx).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun t => -(b t)⁻¹) (fun t => b' t / (b t) ^ 2) hN0_lt hf_cont
    (fun x hx => hf_deriv x ⟨hx.1.le, hx.2.le⟩)
  have hbxξ : b ξ < 0 := lt_of_le_of_lt (hneg_all ξ hξ.2.le) hlt
  have hsq_pos : 0 < (b ξ) ^ 2 := sq_pos_of_neg hbxξ
  have hderiv_ge : (1 / 2 : ℝ) < b' ξ / (b ξ) ^ 2 := by
    rw [lt_div_iff₀ hsq_pos]
    linarith [hquad ξ (le_trans hξ.2.le hN1)]
  rw [hslope, lt_div_iff₀ (sub_pos.mpr hN0_lt)] at hderiv_ge
  -- Now `- (b N0)⁻¹ > 0`, whereas `-(b N1)⁻¹ - (1/2)(N1 - N0) = -1/2 < 0`!
  have hb0_neg : b N0 < 0 := lt_of_le_of_lt (hneg_all N0 hN0_lt.le) hlt
  have hinv0_pos : 0 < -(b N0)⁻¹ := by
    have : (b N0)⁻¹ < 0 := inv_lt_zero.mpr hb0_neg
    linarith
  have hdiff_calc : N1 - N0 = 2 / (-b N1) + 1 := by
    dsimp [N0]; ring
  have hinv1_eq : -(b N1)⁻¹ = 1 / (-b N1) := by
    field_simp [ne_of_lt hlt]
  have hhalf : (1 / 2 : ℝ) * (N1 - N0) = 1 / (-b N1) + 1 / 2 := by
    rw [hdiff_calc]; ring
  linarith

/-- 5b. Idealized closed-form asymptotic ratio floor (general era `σ = -(1 + ε)`):
    Any `C¹` global past phantom-tail trajectory with `p > σ`, `c > 0`, `0 < R`, `|σ| ≤ 1/R`
    must satisfy `R > 1 / (p - σ)`. -/
theorem ew_tail_ratio_floor
    {σ p c R N_star : ℝ} {b b' : ℝ → ℝ}
    (hc : 0 < c) (hR : 0 < R) (hRσ : |σ| ≤ 1 / R) (hp : σ < p)
    (hderiv : ∀ N ≤ N_star, HasDerivAt b (b' N) N)
    (hineq : ∀ N ≤ N_star,
      b' N ≥ (1 / 2 : ℝ) * (b N) ^ 2 + σ * b N + |b N| / R + c * Real.exp (p * N)) :
    1 / (p - σ) < R := by
  have hb_nonneg : ∀ N ≤ N_star, 0 ≤ b N :=
    ew_tail_no_negative_profile hc hRσ hderiv hineq
  by_contra hle
  push_neg at hle
  -- Set `lam = σ + 1/R`. From `R ≤ 1/(p - σ)`, we get `p ≤ lam`.
  set lam : ℝ := σ + 1 / R
  have hps_pos : 0 < p - σ := sub_pos.mpr hp
  have h_inv : p - σ ≤ 1 / R := by
    rw [le_div_iff₀ hR]
    have hmul := mul_le_mul_of_nonneg_left hle hps_pos.le
    have h1 : (p - σ) * (1 / (p - σ)) = 1 := by field_simp [ne_of_gt hps_pos]
    linarith
  have hp_le_lam : p ≤ lam := by dsimp [lam]; linarith
  -- Consider `g(N) = exp(-lam * N) * b(N)` on `[N0, N_star]`.
  set g : ℝ → ℝ := fun t => Real.exp (-lam * t) * b t
  set g' : ℝ → ℝ := fun t => Real.exp (-lam * t) * (b' t - lam * b t)
  have hg_deriv : ∀ t ≤ N_star, HasDerivAt g (g' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun x => -lam * x) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    have hexp : HasDerivAt (fun x => Real.exp (-lam * x)) (Real.exp (-lam * t) * (-lam)) t :=
      h1.exp
    have hprod := hexp.mul (hderiv t ht)
    convert hprod using 1
    dsimp [g']
    ring
  -- Lower bound `g'(t) ≥ c * exp((p - lam) * N_star) > 0` for all `t ≤ N_star`.
  set K : ℝ := c * Real.exp ((p - lam) * N_star)
  have hK_pos : 0 < K := mul_pos hc (Real.exp_pos _)
  have hg'_ge : ∀ t ≤ N_star, K ≤ g' t := by
    intro t ht
    have hbt : 0 ≤ b t := hb_nonneg t ht
    have h1 := hineq t ht
    rw [abs_of_nonneg hbt] at h1
    have hsq : 0 ≤ (1 / 2 : ℝ) * (b t) ^ 2 := by positivity
    have hdiff_ge : c * Real.exp (p * t) ≤ b' t - lam * b t := by
      have hlam_eq : lam * b t = σ * b t + b t / R := by dsimp [lam]; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff_ge (Real.exp_pos (-lam * t)).le
    have hexp_comb : Real.exp (-lam * t) * (c * Real.exp (p * t)) = c * Real.exp ((p - lam) * t) := by
      rw [← mul_assoc, mul_comm (Real.exp (-lam * t)) c, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have hexp_mono : Real.exp ((p - lam) * N_star) ≤ Real.exp ((p - lam) * t) := by
      apply Real.exp_le_exp.mpr
      have hpl : p - lam ≤ 0 := sub_nonpos.mpr hp_le_lam
      nlinarith
    have hK_le : K ≤ c * Real.exp ((p - lam) * t) :=
      mul_le_mul_of_nonneg_left hexp_mono hc.le
    dsimp [g']
    linarith
  -- Choose `N0 = N_star - (g N_star + 1) / K`.
  have hg_star_nonneg : 0 ≤ g N_star := mul_nonneg (Real.exp_pos _).le (hb_nonneg N_star le_rfl)
  set N0 : ℝ := N_star - (g N_star + 1) / K
  have hN0_lt : N0 < N_star := by
    have hpos_num : 0 < g N_star + 1 := by linarith
    have hfrac : 0 < (g N_star + 1) / K := div_pos hpos_num hK_pos
    linarith
  have hg_cont : ContinuousOn g (Set.Icc N0 N_star) := fun t ht =>
    (hg_deriv t ht.2).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hN0_lt hg_cont
    (fun t ht => hg_deriv t ht.2.le)
  have hK_le_slope : K ≤ (g N_star - g N0) / (N_star - N0) := by
    rw [← hslope]
    exact hg'_ge ξ hξ.2.le
  rw [le_div_iff₀ (sub_pos.mpr hN0_lt)] at hK_le_slope
  have hcalc : K * (N_star - N0) = g N_star + 1 := by
    dsimp [N0]
    field_simp [ne_of_gt hK_pos]
    ring
  have hg0_nonneg : 0 ≤ g N0 := mul_nonneg (Real.exp_pos _).le (hb_nonneg N0 hN0_lt.le)
  linarith

/-- 5c. Idealized matter-era (`σ = 1/2`) closed form with ZERO upper cap on `R`:
    For ANY `p ≥ 1` (covering every phantom power `p = -3 w_∞ > 3`) and ANY `R > 0`,
    any global past `C¹` solution requires `R > 1 / (p - 1/2)`. -/
theorem ew_tail_matter_era_floor
    {p c R N_star : ℝ} {b b' : ℝ → ℝ}
    (hc : 0 < c) (hR : 0 < R) (hp : 1 ≤ p)
    (hderiv : ∀ N ≤ N_star, HasDerivAt b (b' N) N)
    (hineq : ∀ N ≤ N_star,
      b' N ≥ (1 / 2 : ℝ) * (b N) ^ 2 + (1 / 2 : ℝ) * b N + |b N| / R + c * Real.exp (p * N)) :
    1 / (p - 1 / 2) < R := by
  by_cases hR2 : R ≤ 2
  · have hRσ : |(1 / 2 : ℝ)| ≤ 1 / R := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), le_div_iff₀ hR]
      linarith
    exact ew_tail_ratio_floor hc hR hRσ (by linarith) hderiv hineq
  · push_neg at hR2
    have hden : (1 / 2 : ℝ) ≤ p - 1 / 2 := by linarith
    have hfrac : 1 / (p - 1 / 2) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith

/-- 5d. Sharpness / Converse witness for the idealized matter-tail curve:
    Whenever `R > 1 / (p - σ)` (`p > 0`, `p > σ`, `R > 0`, `c > 0`), the explicit `C¹` trajectory
    `b(N) = A * exp(p * N)` with `A = 2*c / (p - (σ + 1/R))` strictly satisfies the ODE inequality
    on `(-∞, N_cap]` for explicit `N_cap = Real.log (c / A^2) / p`. -/
theorem ew_tail_sharp_converse
    {σ p c R : ℝ}
    (hc : 0 < c) (hR : 0 < R) (hp0 : 0 < p) (hp : σ < p) (hRgt : 1 / (p - σ) < R) :
    ∃ A > 0, ∃ N_cap : ℝ, ∀ N ≤ N_cap,
      HasDerivAt (fun t => A * Real.exp (p * t)) (A * p * Real.exp (p * N)) N ∧
      0 < A * Real.exp (p * N) ∧
      A * p * Real.exp (p * N) >
        (1 / 2 : ℝ) * (A * Real.exp (p * N)) ^ 2 + σ * (A * Real.exp (p * N))
          + |A * Real.exp (p * N)| / R + c * Real.exp (p * N) := by
  have hps : 0 < p - σ := sub_pos.mpr hp
  have hinv_lt : 1 / R < p - σ := by
    rw [div_lt_iff₀ hR]
    have hmul := mul_lt_mul_of_pos_left hRgt hps
    have h1 : (p - σ) * (1 / (p - σ)) = 1 := by field_simp [ne_of_gt hps]
    linarith
  set δ : ℝ := p - (σ + 1 / R)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set A : ℝ := 2 * c / δ
  have hA : 0 < A := div_pos (by linarith) hδ
  set N_cap : ℝ := Real.log (c / A ^ 2) / p
  refine ⟨A, hA, N_cap, ?_⟩
  intro N hN
  have hexp_pos : 0 < Real.exp (p * N) := Real.exp_pos _
  have hb_pos : 0 < A * Real.exp (p * N) := mul_pos hA hexp_pos
  have hd : HasDerivAt (fun t => A * Real.exp (p * t)) (A * p * Real.exp (p * N)) N := by
    have h1 : HasDerivAt (fun t => p * t) p N := by simpa using (hasDerivAt_id N).const_mul p
    have h2 := h1.exp.const_mul A
    convert h2 using 1
    ring
  refine ⟨hd, hb_pos, ?_⟩
  rw [abs_of_pos hb_pos]
  -- Bound `exp(p * N) ≤ c / A^2` from `N ≤ log(c / A^2) / p`.
  have h_pN : p * N ≤ Real.log (c / A ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hN hp0.le
    have hcancel : p * N_cap = Real.log (c / A ^ 2) := by
      dsimp [N_cap]; field_simp [ne_of_gt hp0]
    linarith
  have hca_pos : 0 < c / A ^ 2 := div_pos hc (sq_pos_of_pos hA)
  have hexp_le : Real.exp (p * N) ≤ c / A ^ 2 := by
    have := Real.exp_le_exp.mpr h_pN
    rwa [Real.exp_log hca_pos] at this
  have hquad_le : (1 / 2 : ℝ) * A ^ 2 * Real.exp (p * N) ≤ c / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hexp_le (by positivity : (0 : ℝ) ≤ (1 / 2) * A ^ 2)
    have hcalc : (1 / 2 : ℝ) * A ^ 2 * (c / A ^ 2) = c / 2 := by
      field_simp [ne_of_gt hA]
    linarith
  have hAδ : A * δ = 2 * c := by
    dsimp [A]; field_simp [ne_of_gt hδ]
  have hlin : A * p - σ * A - A / R = 2 * c := by
    have : A * p - σ * A - A / R = A * δ := by dsimp [δ]; ring
    linarith
  have h_inner : (1 / 2 : ℝ) * A ^ 2 * Real.exp (p * N) + c < A * p - σ * A - A / R := by
    linarith
  have h_final := mul_lt_mul_of_pos_right h_inner hexp_pos
  have hlhs : ((1 / 2 : ℝ) * A ^ 2 * Real.exp (p * N) + c) * Real.exp (p * N) =
      (1 / 2 : ℝ) * (A * Real.exp (p * N)) ^ 2 + c * Real.exp (p * N) := by ring
  have hrhs : (A * p - σ * A - A / R) * Real.exp (p * N) =
      A * p * Real.exp (p * N) - σ * (A * Real.exp (p * N)) - (A * Real.exp (p * N)) / R := by ring
  linarith

end EarlierWindow

#print axioms EarlierWindow.ew_extension_witness_restriction_U
#print axioms EarlierWindow.ew_extension_witness_restriction_C1
#print axioms EarlierWindow.ew_restriction_exclusion_transfer_U
#print axioms EarlierWindow.ew_restriction_exclusion_transfer_C1
#print axioms EarlierWindow.ew_ratio_monotonicity_U
#print axioms EarlierWindow.ew_class_inclusion
#print axioms EarlierWindow.ew_paired_switch_bound
#print axioms EarlierWindow.ew_tail_no_negative_profile
#print axioms EarlierWindow.ew_tail_ratio_floor
#print axioms EarlierWindow.ew_tail_matter_era_floor
#print axioms EarlierWindow.ew_tail_sharp_converse
