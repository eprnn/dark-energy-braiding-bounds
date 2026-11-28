import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Card P (P-card/CARD.md 44c6096e + Addendum 1 c6826db7) — Machine-Checked General-Enthalpy Theorems (Lean v4.24.0, trust=0)

Proves all formal foundations required by Card P §2 and §4.1:
1. `cardP_general_enthalpy_identity`: Bellini-Sawicki (1404.3713 Eqs. 3.5, 3.8, 3.15) stability
   expression with general minimally coupled external enthalpy `S_ext = 3*(Omega_ext + Pi_ext)/E^2`
   decouples identically under `alpha_B = b_c - alpha_M`.
2. `cardP_F1_external_cancellation`: For any flat CPL background `E^2 = Omega_ext + Omega_DE * X`
   with covariantly conserved external sector (`a * Omega_ext' = -3*(Omega_ext + Pi_ext)`) and
   CPL dark energy (`a * X' = -3*(1 + w)*X`), at `F = 1` ALL external matter/radiation/neutrinos
   cancel identically out of `-2*eps - S_ext = 3*Omega_DE*X*(1 + w)/E^2`.
3. `cardP_residual_sandwich` & `cardP_E_band_sandwich`: Exact covariant conservation plus
   `0 <= Pi_res(a) <= Omega_res(a)/3` on `[l, 1]` implies `U0/a^3 <= Omega_res(a) <= U0/a^4`
   and hence `E_lo(a) <= E(a) <= E_hi(a)` without any CAMB-version mass assumption.
4. `cardP_Dpos_compatible`: Exact endpoint positivity `1 + w0 > 0` and `1 + w0 + 2*wa/3 > 0`
   implies `1 + w(a) > 0` for all `a in [1/3, 1]`, certifying `(F = 1, b_c = 0)` strictly
   admissible for every matched flat-CPL background.
5. `cardP_F1_compact_pointwise`, `cardP_F1_band_integrand_le`, and `cardP_F1_band_exclusion_theorem`:
   Sound `F = 1` compact-support dual obstruction over the full Level E-Band `[E_lo, E_hi]`.
6. `cardP_general_enthalpy_M_obstruction`: General-enthalpy `beta = 2` zero-`F'`-zero-`F''`
   Card M global obstruction theorem for arbitrary `S_ext(a) >= 0`.
-/

namespace CardPProof

open Set Filter Topology MeasureTheory

/-- Bellini-Sawicki stability expression `q` with general external enthalpy ratio `S_ext`. -/
noncomputable def q_BS_ext (a E Ep F Fp aB aBp S_ext : ℝ) : ℝ :=
  (2 - aB) * (-(a * Ep / E) + aB / 2 + a * Fp / F) + a * aBp - S_ext / F

/-- 1. Exact decoupled identity with general external enthalpy `S_ext`. -/
theorem cardP_general_enthalpy_identity
    {a E Ep F Fp b bp aM aMp S_ext : ℝ}
    (haM : aM = a * Fp / F) :
    let eps := a * Ep / E
    let aB := b - aM
    let aBp := bp - aMp
    q_BS_ext a E Ep F Fp aB aBp S_ext =
      (a * bp + (1 + eps) * b - b ^ 2 / 2) +
      (-a * aMp + (1 - eps) * aM + aM ^ 2 / 2) -
      2 * eps - S_ext / F := by
  intro eps aB aBp
  dsimp [q_BS_ext, aB, aBp, eps]
  rw [← haM]
  ring

/-- 2. Exact `F = 1` external cancellation: baryons, CDM, photons, massless and massive neutrinos
cancel identically out of `-2*eps - S_ext = 3*Omega_DE*X*(1 + w)/E^2`. -/
theorem cardP_F1_external_cancellation
    {a E Ep Omega_ext Omega_ext_p Pi_ext Omega_DE X Xp w : ℝ}
    (ha : a ≠ 0) (hE : E ≠ 0)
    (hFried : 2 * E * Ep = Omega_ext_p + Omega_DE * Xp)
    (hConsExt : a * Omega_ext_p = -3 * (Omega_ext + Pi_ext))
    (hConsDE : a * Xp = -3 * (1 + w) * X) :
    -(2 * (a * Ep / E)) - 3 * (Omega_ext + Pi_ext) / E ^ 2 =
      3 * Omega_DE * X * (1 + w) / E ^ 2 := by
  have h1 : a * (2 * E * Ep) = -3 * (Omega_ext + Pi_ext) - 3 * Omega_DE * (1 + w) * X := by
    calc a * (2 * E * Ep) = a * Omega_ext_p + Omega_DE * (a * Xp) := by rw [hFried]; ring
      _ = -3 * (Omega_ext + Pi_ext) + Omega_DE * (-3 * (1 + w) * X) := by rw [hConsExt, hConsDE]
      _ = -3 * (Omega_ext + Pi_ext) - 3 * Omega_DE * (1 + w) * X := by ring
  have h2 : -(2 * (a * Ep / E)) = -(a * (2 * E * Ep)) / E ^ 2 := by
    field_simp [hE]
  rw [h2, h1]
  have _ := ha
  field_simp [hE]
  ring

/-- 3a. Exact residual-enthalpy sandwich: conservation plus `0 <= Pi_res <= Omega_res/3`
forces `U0 / a^3 <= Omega_res(a) <= U0 / a^4` on `[l, 1]`. -/
theorem cardP_residual_sandwich
    {l U0 : ℝ} {Omega_res Omega_res_p Pi_res : ℝ → ℝ}
    (hl : 0 < l) (hl1 : l ≤ 1)
    (hC : ContinuousOn Omega_res (Icc l 1))
    (hd : ∀ a ∈ Ioo l 1, HasDerivAt Omega_res (Omega_res_p a) a)
    (h1 : Omega_res 1 = U0)
    (hCons : ∀ a ∈ Ioo l 1, a * Omega_res_p a = -3 * (Omega_res a + Pi_res a))
    (hEoS : ∀ a ∈ Ioo l 1, 0 ≤ Pi_res a ∧ Pi_res a ≤ Omega_res a / 3) :
    ∀ a ∈ Icc l 1, U0 / a ^ 3 ≤ Omega_res a ∧ Omega_res a ≤ U0 / a ^ 4 := by
  intro a ha
  have ha_pos : 0 < a := lt_of_lt_of_le hl ha.1
  have ha3_pos : 0 < a ^ 3 := pow_pos ha_pos 3
  have ha4_pos : 0 < a ^ 4 := pow_pos ha_pos 4
  rcases eq_or_lt_of_le ha.2 with rfl | hlt
  · rw [one_pow, one_pow, div_one, h1]
    exact ⟨le_refl _, le_refl _⟩
  · have hsub : Icc a 1 ⊆ Icc l 1 := Icc_subset_Icc_left ha.1
    have hsub_oo : Ioo a 1 ⊆ Ioo l 1 := Ioo_subset_Ioo_left ha.1
    have hf3_c : ContinuousOn (fun x => x ^ 3 * Omega_res x) (Icc a 1) :=
      ((continuousOn_pow 3).mul hC).mono hsub
    have hf3_d : ∀ x ∈ Ioo a 1, HasDerivAt (fun t => t ^ 3 * Omega_res t)
        (3 * x ^ 2 * Omega_res x + x ^ 3 * Omega_res_p x) x := fun x hx => by
      convert (hasDerivAt_pow 3 x).mul (hd x (hsub_oo hx)) using 1
    obtain ⟨c3, hc3, hslope3⟩ := exists_hasDerivAt_eq_slope (fun t => t ^ 3 * Omega_res t)
      (fun x => 3 * x ^ 2 * Omega_res x + x ^ 3 * Omega_res_p x) hlt hf3_c hf3_d
    have hder3_np : 3 * c3 ^ 2 * Omega_res c3 + c3 ^ 3 * Omega_res_p c3 ≤ 0 := by
      have hc := hCons c3 (hsub_oo hc3)
      have he := (hEoS c3 (hsub_oo hc3)).1
      have hval : 3 * c3 ^ 2 * Omega_res c3 + c3 ^ 3 * Omega_res_p c3 = -3 * c3 ^ 2 * Pi_res c3 := by
        calc 3 * c3 ^ 2 * Omega_res c3 + c3 ^ 3 * Omega_res_p c3
            = 3 * c3 ^ 2 * Omega_res c3 + c3 ^ 2 * (c3 * Omega_res_p c3) := by ring
          _ = 3 * c3 ^ 2 * Omega_res c3 + c3 ^ 2 * (-3 * (Omega_res c3 + Pi_res c3)) := by rw [hc]
          _ = -3 * c3 ^ 2 * Pi_res c3 := by ring
      rw [hval]; nlinarith [sq_nonneg c3]
    have hlo : U0 ≤ a ^ 3 * Omega_res a := by
      have h1a : 0 < 1 - a := by linarith
      have hfrac : ((1 : ℝ) ^ 3 * Omega_res 1 - a ^ 3 * Omega_res a) / (1 - a) ≤ 0 := by
        linarith
      have hnum : (1 : ℝ) ^ 3 * Omega_res 1 - a ^ 3 * Omega_res a ≤ 0 :=
        (div_nonpos_iff.mp hfrac).elim (fun h => by linarith) (fun h => h.1)
      rw [one_pow, one_mul, h1] at hnum
      linarith
    have hf4_c : ContinuousOn (fun x => x ^ 4 * Omega_res x) (Icc a 1) :=
      ((continuousOn_pow 4).mul hC).mono hsub
    have hf4_d : ∀ x ∈ Ioo a 1, HasDerivAt (fun t => t ^ 4 * Omega_res t)
        (4 * x ^ 3 * Omega_res x + x ^ 4 * Omega_res_p x) x := fun x hx => by
      convert (hasDerivAt_pow 4 x).mul (hd x (hsub_oo hx)) using 1
    obtain ⟨c4, hc4, hslope4⟩ := exists_hasDerivAt_eq_slope (fun t => t ^ 4 * Omega_res t)
      (fun x => 4 * x ^ 3 * Omega_res x + x ^ 4 * Omega_res_p x) hlt hf4_c hf4_d
    have hder4_nn : 0 ≤ 4 * c4 ^ 3 * Omega_res c4 + c4 ^ 4 * Omega_res_p c4 := by
      have hc := hCons c4 (hsub_oo hc4)
      have he := (hEoS c4 (hsub_oo hc4)).2
      have hval : 4 * c4 ^ 3 * Omega_res c4 + c4 ^ 4 * Omega_res_p c4 =
          c4 ^ 3 * (Omega_res c4 - 3 * Pi_res c4) := by
        calc 4 * c4 ^ 3 * Omega_res c4 + c4 ^ 4 * Omega_res_p c4
            = 4 * c4 ^ 3 * Omega_res c4 + c4 ^ 3 * (c4 * Omega_res_p c4) := by ring
          _ = 4 * c4 ^ 3 * Omega_res c4 + c4 ^ 3 * (-3 * (Omega_res c4 + Pi_res c4)) := by rw [hc]
          _ = c4 ^ 3 * (Omega_res c4 - 3 * Pi_res c4) := by ring
      rw [hval]
      have hc4_pos : 0 < c4 := lt_trans ha_pos hc4.1
      exact mul_nonneg (pow_nonneg hc4_pos.le 3) (by linarith)
    have hhi : a ^ 4 * Omega_res a ≤ U0 := by
      have h1a : 0 < 1 - a := by linarith
      have hfrac : 0 ≤ ((1 : ℝ) ^ 4 * Omega_res 1 - a ^ 4 * Omega_res a) / (1 - a) := by
        linarith
      have hnum : 0 ≤ (1 : ℝ) ^ 4 * Omega_res 1 - a ^ 4 * Omega_res a :=
        (div_nonneg_iff.mp hfrac).elim (fun h => h.1) (fun h => by linarith)
      rw [one_pow, one_mul, h1] at hnum
      linarith
    have _ := hl1
    exact ⟨(div_le_iff₀ ha3_pos).mpr (by linarith), (le_div_iff₀ ha4_pos).mpr (by linarith)⟩

/-- 3b. Direct corollary: `E_lo <= E <= E_hi` whenever `E^2 = Omega_bc/a^3 + Omega_res + Omega_DE*X`. -/
theorem cardP_E_band_sandwich
    {a E E_lo E_hi Omega_bc Omega_res U0 Omega_DE X : ℝ}
    (hE_nn : 0 ≤ E) (hEhi_nn : 0 ≤ E_hi)
    (hres_lo : U0 / a ^ 3 ≤ Omega_res) (hres_hi : Omega_res ≤ U0 / a ^ 4)
    (hE2 : E ^ 2 = Omega_bc / a ^ 3 + Omega_res + Omega_DE * X)
    (hElo2 : E_lo ^ 2 = (Omega_bc + U0) / a ^ 3 + Omega_DE * X)
    (hEhi2 : E_hi ^ 2 = Omega_bc / a ^ 3 + U0 / a ^ 4 + Omega_DE * X) :
    E_lo ≤ E ∧ E ≤ E_hi := by
  have hsq_lo : E_lo ^ 2 ≤ E ^ 2 := by
    rw [hElo2, hE2, add_div]; linarith
  have hsq_hi : E ^ 2 ≤ E_hi ^ 2 := by
    rw [hE2, hEhi2]; linarith
  constructor
  · nlinarith
  · nlinarith

/-- 4. Positive-DE compatibility control (`D_pos`): if `1 + w0 > 0` and `1 + w0 + (2/3)*wa > 0`,
then `1 + w(a) > 0` on all of `[1/3, 1]` and `(F = 1, b_c = 0)` is strictly admissible. -/
theorem cardP_Dpos_compatible
    {w0 wa a E Omega_DE X R : ℝ}
    (ha : a ∈ Icc ((1 : ℝ) / 3) 1)
    (hw1 : 0 < 1 + w0) (hw3 : 0 < 1 + w0 + 2 / 3 * wa)
    (hE : 0 < E) (hDE : 0 < Omega_DE) (hX : 0 < X) (hR : 0 ≤ R) :
    let w := w0 + wa * (1 - a)
    let q0 := 3 * Omega_DE * X * (1 + w) / E ^ 2
    0 < 1 + w ∧ 0 < q0 ∧ |(0 : ℝ)| ≤ R * q0 := by
  intro w q0
  have ht1 : 0 ≤ 3 * a - 1 := by linarith [ha.1]
  have ht2 : 0 ≤ 1 - a := by linarith [ha.2]
  have hcomb : 1 + w = (3 * a - 1) / 2 * (1 + w0) + 3 * (1 - a) / 2 * (1 + w0 + 2 / 3 * wa) := by
    dsimp [w]; ring
  have hw_pos : 0 < 1 + w := by
    rw [hcomb]
    by_cases h1 : a = 1
    · subst h1; linarith
    · have h2 : 0 < 1 - a := lt_of_le_of_ne ht2 (Ne.symm (sub_ne_zero.mpr (Ne.symm h1)))
      have p1 : 0 ≤ (3 * a - 1) / 2 * (1 + w0) := mul_nonneg (by linarith) hw1.le
      have p2 : 0 < 3 * (1 - a) / 2 * (1 + w0 + 2 / 3 * wa) := mul_pos (by linarith) hw3
      linarith
  have hq_pos : 0 < q0 := by
    dsimp [q0]
    positivity
  refine ⟨hw_pos, hq_pos, ?_⟩
  rw [abs_zero]
  exact mul_nonneg hR hq_pos.le

/-- Helper: optimal clamp minimizing `(2*a*vp - gam*v)^2` over `|gam| <= 1/R`. -/
lemma cardP_optimal_clamp_exists
    {a v vp R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ∃ gam : ℝ, |gam| ≤ 1 / R ∧
      (2 * a * vp - gam * v) ^ 2 = (max 0 (2 * a * |vp| - |v| / R)) ^ 2 := by
  by_cases hv : v = 0
  · subst hv
    refine ⟨0, by rw [abs_zero]; positivity, ?_⟩
    rw [mul_zero, sub_zero, abs_zero, zero_div, sub_zero]
    have hnn : 0 ≤ 2 * a * |vp| := by positivity
    rw [max_eq_right hnn]
    calc (2 * a * vp) ^ 2 = (2 * a) ^ 2 * vp ^ 2 := by ring
      _ = (2 * a) ^ 2 * |vp| ^ 2 := by rw [sq_abs]
      _ = (2 * a * |vp|) ^ 2 := by ring
  · set u := 2 * a * vp / v
    set gam := max (-(1 / R)) (min (1 / R) u)
    have hRinv : 0 < 1 / R := by positivity
    have hgam_abs : |gam| ≤ 1 / R := by
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    refine ⟨gam, hgam_abs, ?_⟩
    have hfac : 2 * a * vp - gam * v = v * (u - gam) := by
      dsimp [u]; field_simp [hv]
    rw [hfac, mul_pow]
    have habs_diff : |v| * |u - gam| = max 0 (2 * a * |vp| - |v| / R) := by
      have hv_pos : 0 < |v| := abs_pos.mpr hv
      have hu_abs : |v| * |u| = 2 * a * |vp| := by
        rw [← abs_mul]
        have : v * u = 2 * a * vp := by dsimp [u]; field_simp [hv]
        rw [this, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ha]
      by_cases hbig : 1 / R ≤ |u|
      · have hdist : |u - gam| = |u| - 1 / R := by
          rcases le_or_gt 0 u with hu0 | hu0
          · have h1 : 1 / R ≤ u := by rwa [abs_of_nonneg hu0] at hbig
            have hgam_eq : gam = 1 / R := by
              dsimp [gam]; rw [min_eq_left h1, max_eq_right (by linarith)]
            rw [hgam_eq, abs_of_nonneg (by linarith), abs_of_nonneg hu0]
          · have h1 : u ≤ -(1 / R) := by
              rw [abs_of_neg hu0] at hbig; linarith
            have hgam_eq : gam = -(1 / R) := by
              dsimp [gam]; rw [min_eq_right (by linarith), max_eq_left h1]
            rw [hgam_eq, abs_of_nonpos (by linarith), abs_of_neg hu0]
            linarith
        rw [hdist, mul_sub, hu_abs]
        have hnn : 0 ≤ 2 * a * |vp| - |v| / R := by
          have : |v| * (1 / R) ≤ |v| * |u| := mul_le_mul_of_nonneg_left hbig hv_pos.le
          rw [hu_abs, mul_one_div] at this; linarith
        rw [mul_one_div, max_eq_right hnn]
      · push_neg at hbig
        have hgam_eq : gam = u := by
          have hb := abs_lt.mp hbig
          dsimp [gam]; rw [min_eq_right hb.2.le, max_eq_right hb.1.le]
        rw [hgam_eq, sub_self, abs_zero, mul_zero]
        have hnp : 2 * a * |vp| - |v| / R ≤ 0 := by
          have : |v| * |u| ≤ |v| * (1 / R) := mul_le_mul_of_nonneg_left hbig.le hv_pos.le
          rw [hu_abs, mul_one_div] at this; linarith
        rw [max_eq_left hnp]
    calc v ^ 2 * (u - gam) ^ 2 = |v| ^ 2 * |u - gam| ^ 2 := by rw [sq_abs, sq_abs]
      _ = (|v| * |u - gam|) ^ 2 := by ring
      _ = (max 0 (2 * a * |vp| - |v| / R)) ^ 2 := by rw [habs_diff]

/-- 5a. Exact pointwise `F = 1` compact-support dual inequality using Astra's sharp clamped penalty. -/
theorem cardP_F1_compact_pointwise
    {a E Ep b bp v vp S_ext R : ℝ}
    (ha : 0 < a) (hE : 0 < E) (hR : 0 < R)
    (hcap : |b| ≤ R * q_BS_ext a E Ep 1 0 b bp S_ext) :
    let D := -(2 * (a * Ep / E)) - S_ext
    0 ≤ (2 * v * vp * a * E * b + v ^ 2 * (E + a * Ep) * b + v ^ 2 * a * E * bp) +
        E * (v ^ 2 * D + (max 0 (2 * a * |vp| - |v| / R)) ^ 2 / 2) := by
  intro D
  obtain ⟨gam, hgam_le, hgam_sq⟩ := cardP_optimal_clamp_exists (v := v) (vp := vp) ha hR
  set q := q_BS_ext a E Ep 1 0 b bp S_ext
  have hid :
      (2 * v * vp * a * E * b + v ^ 2 * (E + a * Ep) * b + v ^ 2 * a * E * bp) +
      E * (v ^ 2 * D + (2 * a * vp - gam * v) ^ 2 / 2) =
      E / 2 * (2 * a * vp + (b - gam) * v) ^ 2 + v ^ 2 * E * (q + gam * b) := by
    dsimp [q, q_BS_ext, D]
    field_simp [ne_of_gt hE]
    ring
  rw [← hgam_sq, hid]
  have hsq : 0 ≤ E / 2 * (2 * a * vp + (b - gam) * v) ^ 2 := by positivity
  have hgb : -q ≤ gam * b := by
    have h1 : |gam * b| ≤ q := by
      rw [abs_mul]
      have h2 : |gam| * |b| ≤ (1 / R) * (R * q) :=
        mul_le_mul hgam_le hcap (abs_nonneg b) (by positivity)
      have h3 : (1 / R) * (R * q) = q := by field_simp [ne_of_gt hR]
      linarith
    linarith [neg_abs_le (gam * b)]
  have hlin : 0 ≤ v ^ 2 * E * (q + gam * b) := mul_nonneg (by positivity) (by linarith)
  linarith

/-- 5b. Monotone Level E-Band upper bound on the `F = 1` dual integrand. -/
noncomputable def I_band_F1 (E_lo E_hi Omega_DE X w a v vp R : ℝ) : ℝ :=
  E_hi * (max 0 (2 * a * |vp| - |v| / R)) ^ 2 / 2 +
    3 * Omega_DE * X * (1 + w) * v ^ 2 / (if 1 + w < 0 then E_hi else E_lo)

theorem cardP_F1_band_integrand_le
    {E E_lo E_hi Omega_DE X w a v vp R : ℝ}
    (hElo : 0 < E_lo) (hlo : E_lo ≤ E) (hhi : E ≤ E_hi)
    (hDE : 0 ≤ Omega_DE) (hX : 0 ≤ X) :
    E * (v ^ 2 * (3 * Omega_DE * X * (1 + w) / E ^ 2) +
         (max 0 (2 * a * |vp| - |v| / R)) ^ 2 / 2) ≤
      I_band_F1 E_lo E_hi Omega_DE X w a v vp R := by
  have hE : 0 < E := lt_of_lt_of_le hElo hlo
  have hEhi : 0 < E_hi := lt_of_lt_of_le hE hhi
  have hrewrite :
      E * (v ^ 2 * (3 * Omega_DE * X * (1 + w) / E ^ 2) +
           (max 0 (2 * a * |vp| - |v| / R)) ^ 2 / 2) =
      E * (max 0 (2 * a * |vp| - |v| / R)) ^ 2 / 2 +
        3 * Omega_DE * X * (1 + w) * v ^ 2 / E := by
    field_simp [ne_of_gt hE]
    ring
  rw [hrewrite]
  unfold I_band_F1
  have hkin : E * (max 0 (2 * a * |vp| - |v| / R)) ^ 2 / 2 ≤
      E_hi * (max 0 (2 * a * |vp| - |v| / R)) ^ 2 / 2 := by
    have hnn : 0 ≤ (max 0 (2 * a * |vp| - |v| / R)) ^ 2 / 2 := by positivity
    nlinarith
  have hsrc : 3 * Omega_DE * X * (1 + w) * v ^ 2 / E ≤
      3 * Omega_DE * X * (1 + w) * v ^ 2 / (if 1 + w < 0 then E_hi else E_lo) := by
    split_ifs with hw
    · have hneg : 3 * Omega_DE * X * (1 + w) * v ^ 2 ≤ 0 := by
        have hp : 0 ≤ 3 * Omega_DE * X * v ^ 2 := by positivity
        nlinarith
      have hinv : 1 / E_hi ≤ 1 / E := one_div_le_one_div_of_le hE hhi
      calc 3 * Omega_DE * X * (1 + w) * v ^ 2 / E
          = (3 * Omega_DE * X * (1 + w) * v ^ 2) * (1 / E) := by ring
        _ ≤ (3 * Omega_DE * X * (1 + w) * v ^ 2) * (1 / E_hi) :=
            mul_le_mul_of_nonpos_left hinv hneg
        _ = 3 * Omega_DE * X * (1 + w) * v ^ 2 / E_hi := by ring
    · push_neg at hw
      have hpos : 0 ≤ 3 * Omega_DE * X * (1 + w) * v ^ 2 := by positivity
      have hinv : 1 / E ≤ 1 / E_lo := one_div_le_one_div_of_le hElo hlo
      calc 3 * Omega_DE * X * (1 + w) * v ^ 2 / E
          = (3 * Omega_DE * X * (1 + w) * v ^ 2) * (1 / E) := by ring
        _ ≤ (3 * Omega_DE * X * (1 + w) * v ^ 2) * (1 / E_lo) :=
            mul_le_mul_of_nonneg_left hinv hpos
        _ = 3 * Omega_DE * X * (1 + w) * v ^ 2 / E_lo := by ring
  linarith

/-- 5c. GLOBAL LEVEL E-BAND `F = 1` EXCLUSION THEOREM:
If the band-upper integral `∫ l..r, M_band` is `< 0`, then NO admissible `C^1` minimally coupled
KGB history `b` exists in `A(R, inf)` for ANY conserved background `E in [E_lo, E_hi]`. -/
theorem cardP_F1_band_exclusion_theorem
    {l r Omega_DE R : ℝ}
    {E Ep E_lo E_hi S_ext X w b bp v vp M_band : ℝ → ℝ}
    (hl : 0 < l) (hlr : l ≤ r) (hDE : 0 ≤ Omega_DE) (hR : 0 < R)
    (hE_c : ContinuousOn E (Icc l r)) (hEp_c : ContinuousOn Ep (Icc l r))
    (hb_c : ContinuousOn b (Icc l r)) (hbp_c : ContinuousOn bp (Icc l r))
    (hv_c : ContinuousOn v (Icc l r)) (hvp_c : ContinuousOn vp (Icc l r))
    (hEd : ∀ a ∈ Ioo l r, HasDerivAt E (Ep a) a)
    (hbd : ∀ a ∈ Ioo l r, HasDerivAt b (bp a) a)
    (hvd : ∀ a ∈ Ioo l r, HasDerivAt v (vp a) a)
    (hv_end : v l = 0 ∧ v r = 0)
    (hElo_pos : ∀ a ∈ Icc l r, 0 < E_lo a)
    (hband : ∀ a ∈ Icc l r, E_lo a ≤ E a ∧ E a ≤ E_hi a)
    (hX_nn : ∀ a ∈ Icc l r, 0 ≤ X a)
    (hCancel : ∀ a ∈ Icc l r,
      -(2 * (a * Ep a / E a)) - S_ext a = 3 * Omega_DE * X a * (1 + w a) / E a ^ 2)
    (hcap : ∀ a ∈ Icc l r, |b a| ≤ R * q_BS_ext a (E a) (Ep a) 1 0 (b a) (bp a) (S_ext a))
    (hM_int : IntervalIntegrable M_band volume l r)
    (hM_ge : ∀ a ∈ Icc l r,
      I_band_F1 (E_lo a) (E_hi a) Omega_DE (X a) (w a) a (v a) (vp a) R ≤ M_band a) :
    0 ≤ ∫ a in l..r, M_band a := by
  have ha_pos : ∀ a ∈ Icc l r, 0 < a := fun _ ha => lt_of_lt_of_le hl ha.1
  have hE_pos : ∀ a ∈ Icc l r, 0 < E a := fun a ha => lt_of_lt_of_le (hElo_pos a ha) (hband a ha).1
  let Phi : ℝ → ℝ := fun a => v a ^ 2 * a * E a * b a
  let dPhi : ℝ → ℝ := fun a =>
    2 * v a * vp a * a * E a * b a + v a ^ 2 * (E a + a * Ep a) * b a + v a ^ 2 * a * E a * bp a
  have hPhi_c : ContinuousOn Phi (Icc l r) := by
    dsimp [Phi]; fun_prop
  have hdPhi_c : ContinuousOn dPhi (Icc l r) := by
    dsimp [dPhi]; fun_prop
  have hdPhi_int : IntervalIntegrable dPhi volume l r := hdPhi_c.intervalIntegrable_of_Icc hlr
  have hderiv : ∀ a ∈ Ioo l r, HasDerivAt Phi (dPhi a) a := by
    intro a ha
    have h1 : HasDerivAt (fun x => v x ^ 2) (2 * v a * vp a) a := by
      convert (hvd a ha).pow 2 using 1; ring
    have h2 : HasDerivAt (fun x => x * E x) (E a + a * Ep a) a := by
      convert (hasDerivAt_id a).mul (hEd a ha) using 1; simp only [id_eq]; ring
    have h3 : HasDerivAt (fun x => v x ^ 2 * (x * E x))
        (2 * v a * vp a * (a * E a) + v a ^ 2 * (E a + a * Ep a)) a := h1.mul h2
    have h4 := h3.mul (hbd a ha)
    have hfun : Phi = fun x => v x ^ 2 * (x * E x) * b x := by ext x; dsimp [Phi]; ring
    rw [hfun]
    convert h4 using 1
    dsimp [dPhi]; ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr hPhi_c hderiv hdPhi_int
  have hPhi_zero : Phi r - Phi l = 0 := by
    dsimp [Phi]; rw [hv_end.1, hv_end.2]; ring
  have hnn : 0 ≤ ∫ a in l..r, (dPhi a + M_band a) := by
    apply intervalIntegral.integral_nonneg hlr
    intro a ha
    have hpt := cardP_F1_compact_pointwise (v := v a) (vp := vp a) (ha_pos a ha) (hE_pos a ha) hR (hcap a ha)
    dsimp only at hpt
    rw [hCancel a ha] at hpt
    have hle := cardP_F1_band_integrand_le (w := w a) (v := v a) (vp := vp a) (a := a) (R := R)
                  (hElo_pos a ha) (hband a ha).1 (hband a ha).2 hDE (hX_nn a ha)
    have hM := hM_ge a ha
    dsimp [dPhi]
    linarith
  rw [intervalIntegral.integral_add hdPhi_int hM_int, hFTC, hPhi_zero, zero_add] at hnn
  exact hnn

/-- 5d. Helper on a single subinterval `[a0, a1]`: gives `0 <= (Phi a1 - Phi a0) + ∫ a0..a1, M_band`. -/
lemma cardP_F1_band_piece
    {a0 a1 Omega_DE R : ℝ}
    {E Ep E_lo E_hi S_ext X w b bp v vp M_band : ℝ → ℝ}
    (ha0 : 0 < a0) (hle : a0 ≤ a1) (hDE : 0 ≤ Omega_DE) (hR : 0 < R)
    (hE_c : ContinuousOn E (Icc a0 a1)) (hEp_c : ContinuousOn Ep (Icc a0 a1))
    (hb_c : ContinuousOn b (Icc a0 a1)) (hbp_c : ContinuousOn bp (Icc a0 a1))
    (hv_c : ContinuousOn v (Icc a0 a1)) (hvp_c : ContinuousOn vp (Icc a0 a1))
    (hEd : ∀ a ∈ Ioo a0 a1, HasDerivAt E (Ep a) a)
    (hbd : ∀ a ∈ Ioo a0 a1, HasDerivAt b (bp a) a)
    (hvd : ∀ a ∈ Ioo a0 a1, HasDerivAt v (vp a) a)
    (hElo_pos : ∀ a ∈ Icc a0 a1, 0 < E_lo a)
    (hband : ∀ a ∈ Icc a0 a1, E_lo a ≤ E a ∧ E a ≤ E_hi a)
    (hX_nn : ∀ a ∈ Icc a0 a1, 0 ≤ X a)
    (hCancel : ∀ a ∈ Icc a0 a1,
      -(2 * (a * Ep a / E a)) - S_ext a = 3 * Omega_DE * X a * (1 + w a) / E a ^ 2)
    (hcap : ∀ a ∈ Icc a0 a1, |b a| ≤ R * q_BS_ext a (E a) (Ep a) 1 0 (b a) (bp a) (S_ext a))
    (hM_int : IntervalIntegrable M_band volume a0 a1)
    (hM_ge : ∀ a ∈ Icc a0 a1,
      I_band_F1 (E_lo a) (E_hi a) Omega_DE (X a) (w a) a (v a) (vp a) R ≤ M_band a) :
    0 ≤ (v a1 ^ 2 * a1 * E a1 * b a1 - v a0 ^ 2 * a0 * E a0 * b a0) + ∫ a in a0..a1, M_band a := by
  have ha_pos : ∀ a ∈ Icc a0 a1, 0 < a := fun _ ha => lt_of_lt_of_le ha0 ha.1
  have hE_pos : ∀ a ∈ Icc a0 a1, 0 < E a := fun a ha => lt_of_lt_of_le (hElo_pos a ha) (hband a ha).1
  let Phi : ℝ → ℝ := fun a => v a ^ 2 * a * E a * b a
  let dPhi : ℝ → ℝ := fun a =>
    2 * v a * vp a * a * E a * b a + v a ^ 2 * (E a + a * Ep a) * b a + v a ^ 2 * a * E a * bp a
  have hPhi_c : ContinuousOn Phi (Icc a0 a1) := by dsimp [Phi]; fun_prop
  have hdPhi_c : ContinuousOn dPhi (Icc a0 a1) := by dsimp [dPhi]; fun_prop
  have hdPhi_int : IntervalIntegrable dPhi volume a0 a1 := hdPhi_c.intervalIntegrable_of_Icc hle
  have hderiv : ∀ a ∈ Ioo a0 a1, HasDerivAt Phi (dPhi a) a := by
    intro a ha
    have h1 : HasDerivAt (fun x => v x ^ 2) (2 * v a * vp a) a := by
      convert (hvd a ha).pow 2 using 1; ring
    have h2 : HasDerivAt (fun x => x * E x) (E a + a * Ep a) a := by
      convert (hasDerivAt_id a).mul (hEd a ha) using 1; simp only [id_eq]; ring
    have h3 : HasDerivAt (fun x => v x ^ 2 * (x * E x))
        (2 * v a * vp a * (a * E a) + v a ^ 2 * (E a + a * Ep a)) a := h1.mul h2
    have h4 := h3.mul (hbd a ha)
    have hfun : Phi = fun x => v x ^ 2 * (x * E x) * b x := by ext x; dsimp [Phi]; ring
    rw [hfun]; convert h4 using 1; dsimp [dPhi]; ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hPhi_c hderiv hdPhi_int
  have hnn : 0 ≤ ∫ a in a0..a1, (dPhi a + M_band a) := by
    apply intervalIntegral.integral_nonneg hle
    intro a ha
    have hpt := cardP_F1_compact_pointwise (v := v a) (vp := vp a) (ha_pos a ha) (hE_pos a ha) hR (hcap a ha)
    dsimp only at hpt
    rw [hCancel a ha] at hpt
    have hle_b := cardP_F1_band_integrand_le (w := w a) (v := v a) (vp := vp a) (a := a) (R := R)
                  (hElo_pos a ha) (hband a ha).1 (hband a ha).2 hDE (hX_nn a ha)
    have hM := hM_ge a ha
    dsimp [dPhi]; linarith
  rw [intervalIntegral.integral_add hdPhi_int hM_int, hFTC] at hnn
  exact hnn

/-- 5e. 3-PIECE PIECEWISE-`C^1` LEVEL E-BAND EXCLUSION THEOREM (directly covers the flat-top
`[l, c1] ∪ [c1, c2] ∪ [c2, r]` and 2-piece peak `c1 = c2` test functions with zero corner smoothing). -/
theorem cardP_F1_band_exclusion_3piece
    {l c1 c2 r Omega_DE R : ℝ}
    {E Ep E_lo E_hi S_ext X w b bp v vp1 vp2 vp3 M1 M2 M3 : ℝ → ℝ}
    (hl : 0 < l) (hlc1 : l ≤ c1) (hc12 : c1 ≤ c2) (hc2r : c2 ≤ r)
    (hDE : 0 ≤ Omega_DE) (hR : 0 < R)
    (hE_c : ContinuousOn E (Icc l r)) (hEp_c : ContinuousOn Ep (Icc l r))
    (hb_c : ContinuousOn b (Icc l r)) (hbp_c : ContinuousOn bp (Icc l r))
    (hv_c : ContinuousOn v (Icc l r))
    (hvp1_c : ContinuousOn vp1 (Icc l c1)) (hvp2_c : ContinuousOn vp2 (Icc c1 c2))
    (hvp3_c : ContinuousOn vp3 (Icc c2 r))
    (hEd : ∀ a ∈ Ioo l r, HasDerivAt E (Ep a) a)
    (hbd : ∀ a ∈ Ioo l r, HasDerivAt b (bp a) a)
    (hvd1 : ∀ a ∈ Ioo l c1, HasDerivAt v (vp1 a) a)
    (hvd2 : ∀ a ∈ Ioo c1 c2, HasDerivAt v (vp2 a) a)
    (hvd3 : ∀ a ∈ Ioo c2 r, HasDerivAt v (vp3 a) a)
    (hv_end : v l = 0 ∧ v r = 0)
    (hElo_pos : ∀ a ∈ Icc l r, 0 < E_lo a)
    (hband : ∀ a ∈ Icc l r, E_lo a ≤ E a ∧ E a ≤ E_hi a)
    (hX_nn : ∀ a ∈ Icc l r, 0 ≤ X a)
    (hCancel : ∀ a ∈ Icc l r,
      -(2 * (a * Ep a / E a)) - S_ext a = 3 * Omega_DE * X a * (1 + w a) / E a ^ 2)
    (hcap : ∀ a ∈ Icc l r, |b a| ≤ R * q_BS_ext a (E a) (Ep a) 1 0 (b a) (bp a) (S_ext a))
    (hM1_int : IntervalIntegrable M1 volume l c1)
    (hM2_int : IntervalIntegrable M2 volume c1 c2)
    (hM3_int : IntervalIntegrable M3 volume c2 r)
    (hM1_ge : ∀ a ∈ Icc l c1, I_band_F1 (E_lo a) (E_hi a) Omega_DE (X a) (w a) a (v a) (vp1 a) R ≤ M1 a)
    (hM2_ge : ∀ a ∈ Icc c1 c2, I_band_F1 (E_lo a) (E_hi a) Omega_DE (X a) (w a) a (v a) (vp2 a) R ≤ M2 a)
    (hM3_ge : ∀ a ∈ Icc c2 r, I_band_F1 (E_lo a) (E_hi a) Omega_DE (X a) (w a) a (v a) (vp3 a) R ≤ M3 a) :
    0 ≤ (∫ a in l..c1, M1 a) + (∫ a in c1..c2, M2 a) + (∫ a in c2..r, M3 a) := by
  have hs1 : Icc l c1 ⊆ Icc l r := Icc_subset_Icc_right (le_trans hc12 hc2r)
  have hs2 : Icc c1 c2 ⊆ Icc l r := Icc_subset_Icc hlc1 hc2r
  have hs3 : Icc c2 r ⊆ Icc l r := Icc_subset_Icc_left (le_trans hlc1 hc12)
  have ho1 : Ioo l c1 ⊆ Ioo l r := Ioo_subset_Ioo_right (le_trans hc12 hc2r)
  have ho2 : Ioo c1 c2 ⊆ Ioo l r := Ioo_subset_Ioo hlc1 hc2r
  have ho3 : Ioo c2 r ⊆ Ioo l r := Ioo_subset_Ioo_left (le_trans hlc1 hc12)
  have hp1 := cardP_F1_band_piece hl hlc1 hDE hR
    (hE_c.mono hs1) (hEp_c.mono hs1) (hb_c.mono hs1) (hbp_c.mono hs1) (hv_c.mono hs1) hvp1_c
    (fun a ha => hEd a (ho1 ha)) (fun a ha => hbd a (ho1 ha)) hvd1
    (fun a ha => hElo_pos a (hs1 ha)) (fun a ha => hband a (hs1 ha)) (fun a ha => hX_nn a (hs1 ha))
    (fun a ha => hCancel a (hs1 ha)) (fun a ha => hcap a (hs1 ha)) hM1_int hM1_ge
  have hp2 := cardP_F1_band_piece (lt_of_lt_of_le hl hlc1) hc12 hDE hR
    (hE_c.mono hs2) (hEp_c.mono hs2) (hb_c.mono hs2) (hbp_c.mono hs2) (hv_c.mono hs2) hvp2_c
    (fun a ha => hEd a (ho2 ha)) (fun a ha => hbd a (ho2 ha)) hvd2
    (fun a ha => hElo_pos a (hs2 ha)) (fun a ha => hband a (hs2 ha)) (fun a ha => hX_nn a (hs2 ha))
    (fun a ha => hCancel a (hs2 ha)) (fun a ha => hcap a (hs2 ha)) hM2_int hM2_ge
  have hp3 := cardP_F1_band_piece (lt_of_lt_of_le hl (le_trans hlc1 hc12)) hc2r hDE hR
    (hE_c.mono hs3) (hEp_c.mono hs3) (hb_c.mono hs3) (hbp_c.mono hs3) (hv_c.mono hs3) hvp3_c
    (fun a ha => hEd a (ho3 ha)) (fun a ha => hbd a (ho3 ha)) hvd3
    (fun a ha => hElo_pos a (hs3 ha)) (fun a ha => hband a (hs3 ha)) (fun a ha => hX_nn a (hs3 ha))
    (fun a ha => hCancel a (hs3 ha)) (fun a ha => hcap a (hs3 ha)) hM3_int hM3_ge
  have hvl : v l ^ 2 * l * E l * b l = 0 := by rw [hv_end.1]; ring
  have hvr : v r ^ 2 * r * E r * b r = 0 := by rw [hv_end.2]; ring
  linarith

/-- 6. General-enthalpy Card M dual coefficients and global obstruction (`S_ext(a) >= 0`). -/
noncomputable def A_dual_ext (S_ext E v : ℝ) : ℝ := S_ext * E * v ^ 2

noncomputable def C_dual_ext (a E Ep v vp gam gamp : ℝ) : ℝ :=
  E * v ^ 2 * gam * (3 + a * Ep / E) + 2 * a * E * v * vp * gam + a * E * v ^ 2 * gamp

noncomputable def B_dual_ext (a E Ep v vp gam gamp : ℝ) : ℝ :=
  2 * E * (a * vp + (1 - gam / 2) * v) ^ 2 + C_dual_ext a E Ep v vp gam gamp

noncomputable def K0_dual_ext (a E Ep v vp gam gamp : ℝ) : ℝ :=
  -C_dual_ext a E Ep v vp gam gamp - 4 * a * E * v * vp + 2 * E * gam * v ^ 2 -
    2 * E * v ^ 2 - 2 * a * Ep * v ^ 2

noncomputable def I_quad_ext (S_ext a E Ep v vp gam gamp r : ℝ) : ℝ :=
  -(A_dual_ext S_ext E v) * r ^ 2 + (B_dual_ext a E Ep v vp gam gamp) * r +
    K0_dual_ext a E Ep v vp gam gamp

noncomputable def Phi_M_ext (E F aB v gam : ℝ → ℝ) (a : ℝ) : ℝ :=
  v a ^ 2 * a * E a * ((aB a - 2) / F a + 2 - gam a * (1 / F a - 1))

noncomputable def dPhi_M_ext (a E Ep F Fp aB aBp v vp gam gamp : ℝ) : ℝ :=
  (2 * v * vp * a * E + v ^ 2 * (E + a * Ep)) *
    ((aB - 2) / F + 2 - gam * (1 / F - 1)) +
  v ^ 2 * a * E *
    ((aBp * F - (aB - 2) * Fp) / F ^ 2 - gamp * (1 / F - 1) + gam * Fp / F ^ 2)

noncomputable def quadMax_ext (A B K0 r_lo r_hi : ℝ) : ℝ :=
  let r_star :=
    if A ≤ 0 then (if 0 ≤ B then r_hi else r_lo)
    else max r_lo (min r_hi (B / (2 * A)));
  (-A) * r_star ^ 2 + B * r_star + K0

theorem cardP_quadMax_le
    {A B K0 r_lo r_hi r : ℝ}
    (hA : 0 ≤ A) (hlr : r_lo ≤ r_hi) (hr : r ∈ Icc r_lo r_hi) :
    -A * r ^ 2 + B * r + K0 ≤ quadMax_ext A B K0 r_lo r_hi := by
  unfold quadMax_ext
  by_cases hA0 : A ≤ 0
  · have hAeq : A = 0 := le_antisymm hA0 hA
    subst hAeq; simp only [le_refl, ↓reduceIte]
    split_ifs with hB
    · nlinarith [hr.2]
    · nlinarith [hr.1]
  · have hApos : 0 < A := lt_of_not_ge hA0
    simp only [hA0, ↓reduceIte]
    set v0 := B / (2 * A)
    set rs := max r_lo (min r_hi v0)
    have hB : B = 2 * A * v0 := by dsimp [v0]; field_simp [ne_of_gt hApos]
    have hdiff : (-A * rs ^ 2 + B * rs + K0) - (-A * r ^ 2 + B * r + K0) =
                 A * ((r - v0) ^ 2 - (rs - v0) ^ 2) := by rw [hB]; ring
    suffices hsq : (rs - v0) ^ 2 ≤ (r - v0) ^ 2 by
      have : 0 ≤ A * ((r - v0) ^ 2 - (rs - v0) ^ 2) := mul_nonneg hA (by linarith)
      linarith
    have hrs : |rs - v0| ≤ |r - v0| := by
      rw [abs_le]
      rcases le_total v0 r_lo with hv1 | hv1
      · have hrs_eq : rs = r_lo := max_eq_left (le_trans (min_le_right _ _) hv1)
        rw [hrs_eq]; constructor <;> linarith [hr.1, le_abs_self (r - v0)]
      · rcases le_total r_hi v0 with hv2 | hv2
        · have hrs_eq : rs = r_hi := by dsimp [rs]; rw [min_eq_left hv2, max_eq_right hlr]
          rw [hrs_eq]; constructor <;> linarith [hr.2, neg_le_abs (r - v0)]
        · have hrs_eq : rs = v0 := by dsimp [rs]; rw [min_eq_right hv2, max_eq_right hv1]
          rw [hrs_eq, sub_self]; constructor <;> linarith [abs_nonneg (r - v0)]
    exact sq_le_sq.mpr hrs

theorem cardP_zero_Fderiv_ext_identity
    {a E Ep F Fp aB aBp v vp gam gamp S_ext : ℝ}
    (hE : E ≠ 0) (hF : F ≠ 0) :
    let b_c := aB + a * Fp / F
    let q := q_BS_ext a E Ep F Fp aB aBp S_ext
    dPhi_M_ext a E Ep F Fp aB aBp v vp gam gamp +
      I_quad_ext S_ext a E Ep v vp gam gamp (1 / F) =
    E / (2 * F) * (2 * a * vp + (aB - gam) * v) ^ 2 +
      v ^ 2 * E / F * (q + gam * b_c) := by
  intro b_c q
  dsimp [dPhi_M_ext, I_quad_ext, A_dual_ext, B_dual_ext, C_dual_ext, K0_dual_ext, q, q_BS_ext, b_c]
  field_simp [hE, hF]
  ring

theorem cardP_general_enthalpy_M_obstruction
    {l r R BF : ℝ}
    {E Ep F Fp aB aBp v vp gam gamp S_ext M_dom : ℝ → ℝ}
    (hl : 0 < l) (hlr : l ≤ r) (hR : 0 < R) (hBF0 : 0 ≤ BF) (hBF1 : BF < 1)
    (hE_c : ContinuousOn E (Icc l r)) (hEp_c : ContinuousOn Ep (Icc l r))
    (hF_c : ContinuousOn F (Icc l r)) (hFp_c : ContinuousOn Fp (Icc l r))
    (haB_c : ContinuousOn aB (Icc l r)) (haBp_c : ContinuousOn aBp (Icc l r))
    (hv_c : ContinuousOn v (Icc l r)) (hvp_c : ContinuousOn vp (Icc l r))
    (hgam_c : ContinuousOn gam (Icc l r)) (hgamp_c : ContinuousOn gamp (Icc l r))
    (hE_pos : ∀ a ∈ Icc l r, 0 < E a)
    (hS_nn : ∀ a ∈ Icc l r, 0 ≤ S_ext a)
    (hF_band : ∀ a ∈ Icc l r, 1 - BF ≤ F a ∧ F a ≤ 1 + BF)
    (hEd : ∀ a ∈ Ioo l r, HasDerivAt E (Ep a) a)
    (hFd : ∀ a ∈ Ioo l r, HasDerivAt F (Fp a) a)
    (haBd : ∀ a ∈ Ioo l r, HasDerivAt aB (aBp a) a)
    (hvd : ∀ a ∈ Ioo l r, HasDerivAt v (vp a) a)
    (hgamd : ∀ a ∈ Ioo l r, HasDerivAt gam (gamp a) a)
    (hv_end : v l = 0 ∧ v r = 0)
    (hgam_cap : ∀ a ∈ Icc l r, |gam a| ≤ 1 / R)
    (hcap : ∀ a ∈ Icc l r,
      |aB a + a * Fp a / F a| ≤ R * q_BS_ext a (E a) (Ep a) (F a) (Fp a) (aB a) (aBp a) (S_ext a))
    (hM_int : IntervalIntegrable M_dom volume l r)
    (hM_ge : ∀ a ∈ Icc l r,
      quadMax_ext (A_dual_ext (S_ext a) (E a) (v a))
                  (B_dual_ext a (E a) (Ep a) (v a) (vp a) (gam a) (gamp a))
                  (K0_dual_ext a (E a) (Ep a) (v a) (vp a) (gam a) (gamp a))
                  (1 / (1 + BF)) (1 / (1 - BF)) ≤ M_dom a) :
    0 ≤ ∫ a in l..r, M_dom a := by
  have _ := hl
  have hF_pos : ∀ a ∈ Icc l r, 0 < F a := fun a ha => lt_of_lt_of_le (by linarith) (hF_band a ha).1
  have hr_le : (1 : ℝ) / (1 + BF) ≤ 1 / (1 - BF) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hPhi_c : ContinuousOn (Phi_M_ext E F aB v gam) (Icc l r) := by
    unfold Phi_M_ext
    have h1 : ContinuousOn (fun a => (aB a - 2) / F a) (Icc l r) :=
      (haB_c.sub continuousOn_const).div hF_c (fun a ha => (hF_pos a ha).ne')
    have h2 : ContinuousOn (fun a => 1 / F a - 1) (Icc l r) :=
      (continuousOn_const.div hF_c (fun a ha => (hF_pos a ha).ne')).sub continuousOn_const
    fun_prop
  have hdPhi_c : ContinuousOn (fun a =>
      dPhi_M_ext a (E a) (Ep a) (F a) (Fp a) (aB a) (aBp a) (v a) (vp a) (gam a) (gamp a)) (Icc l r) := by
    unfold dPhi_M_ext
    have hF0 : ∀ a ∈ Icc l r, F a ≠ 0 := fun a ha => (hF_pos a ha).ne'
    have hF20 : ∀ a ∈ Icc l r, F a ^ 2 ≠ 0 := fun a ha => pow_ne_zero 2 (hF0 a ha)
    have h1 : ContinuousOn (fun a => (aB a - 2) / F a) (Icc l r) :=
      (haB_c.sub continuousOn_const).div hF_c hF0
    have h2 : ContinuousOn (fun a => 1 / F a - 1) (Icc l r) :=
      (continuousOn_const.div hF_c hF0).sub continuousOn_const
    have h3 : ContinuousOn (fun a => (aBp a * F a - (aB a - 2) * Fp a) / F a ^ 2) (Icc l r) :=
      ((haBp_c.mul hF_c).sub ((haB_c.sub continuousOn_const).mul hFp_c)).div (hF_c.pow 2) hF20
    have h4 : ContinuousOn (fun a => gam a * Fp a / F a ^ 2) (Icc l r) :=
      (hgam_c.mul hFp_c).div (hF_c.pow 2) hF20
    fun_prop
  have hdPhi_int : IntervalIntegrable (fun a =>
      dPhi_M_ext a (E a) (Ep a) (F a) (Fp a) (aB a) (aBp a) (v a) (vp a) (gam a) (gamp a)) volume l r :=
    hdPhi_c.intervalIntegrable_of_Icc hlr
  have hderiv : ∀ a ∈ Ioo l r, HasDerivAt (Phi_M_ext E F aB v gam)
      (dPhi_M_ext a (E a) (Ep a) (F a) (Fp a) (aB a) (aBp a) (v a) (vp a) (gam a) (gamp a)) a := by
    intro a ha
    have hacc : a ∈ Icc l r := ⟨ha.1.le, ha.2.le⟩
    have hFne := (hF_pos a hacc).ne'
    have h1 : HasDerivAt (fun x => v x ^ 2) (2 * v a * vp a) a := by
      convert (hvd a ha).pow 2 using 1; ring
    have h2 : HasDerivAt (fun x => x * E x) (E a + a * Ep a) a := by
      convert (hasDerivAt_id a).mul (hEd a ha) using 1; simp only [id_eq]; ring
    have h3 : HasDerivAt (fun x => v x ^ 2 * x * E x)
        (2 * v a * vp a * a * E a + v a ^ 2 * (E a + a * Ep a)) a := by
      have hfun : (fun x => v x ^ 2 * x * E x) = (fun x => v x ^ 2 * (x * E x)) := by ext x; ring
      rw [hfun]; convert h1.mul h2 using 1; ring
    have h4 : HasDerivAt (fun x => (aB x - 2) / F x)
        ((aBp a * F a - (aB a - 2) * Fp a) / F a ^ 2) a :=
      ((haBd a ha).sub_const 2).div (hFd a ha) hFne
    have h5 : HasDerivAt (fun x => 1 / F x - 1) (-Fp a / F a ^ 2) a := by
      convert ((hasDerivAt_const a (1 : ℝ)).div (hFd a ha) hFne).sub_const 1 using 1
      simp [zero_mul, one_mul, zero_sub]
    have h6 := (hgamd a ha).mul h5
    have h7 : HasDerivAt (fun x => (aB x - 2) / F x + 2 - gam x * (1 / F x - 1))
        ((aBp a * F a - (aB a - 2) * Fp a) / F a ^ 2 -
          gamp a * (1 / F a - 1) + gam a * Fp a / F a ^ 2) a := by
      convert (h4.add_const 2).sub h6 using 1; ring
    exact h3.mul h7
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr hPhi_c hderiv hdPhi_int
  have hPhi_zero : Phi_M_ext E F aB v gam r - Phi_M_ext E F aB v gam l = 0 := by
    dsimp [Phi_M_ext]; rw [hv_end.1, hv_end.2]; ring
  have hnn : 0 ≤ ∫ a in l..r,
      (dPhi_M_ext a (E a) (Ep a) (F a) (Fp a) (aB a) (aBp a) (v a) (vp a) (gam a) (gamp a) + M_dom a) := by
    apply intervalIntegral.integral_nonneg hlr
    intro a ha
    have hid := cardP_zero_Fderiv_ext_identity (a := a) (Ep := Ep a) (Fp := Fp a)
                  (aB := aB a) (aBp := aBp a) (v := v a) (vp := vp a) (gam := gam a)
                  (gamp := gamp a) (S_ext := S_ext a) (hE_pos a ha).ne' (hF_pos a ha).ne'
    dsimp only at hid
    set b_c := aB a + a * Fp a / F a
    set q := q_BS_ext a (E a) (Ep a) (F a) (Fp a) (aB a) (aBp a) (S_ext a)
    have hsq : 0 ≤ E a / (2 * F a) * (2 * a * vp a + (aB a - gam a) * v a) ^ 2 := by
      have hEa := hE_pos a ha; have hFa := hF_pos a ha; positivity
    have hgb : -q ≤ gam a * b_c := by
      have h1 : |gam a * b_c| ≤ q := by
        rw [abs_mul]
        have h2 : |gam a| * |b_c| ≤ (1 / R) * (R * q) :=
          mul_le_mul (hgam_cap a ha) (hcap a ha) (abs_nonneg b_c) (by positivity)
        have h3 : (1 / R) * (R * q) = q := by field_simp [ne_of_gt hR]
        linarith
      linarith [neg_abs_le (gam a * b_c)]
    have hlin : 0 ≤ v a ^ 2 * E a / F a * (q + gam a * b_c) := by
      have hEa := hE_pos a ha; have hFa := hF_pos a ha
      exact mul_nonneg (by positivity) (by linarith)
    have hpt : 0 ≤ dPhi_M_ext a (E a) (Ep a) (F a) (Fp a) (aB a) (aBp a) (v a) (vp a) (gam a) (gamp a) +
        I_quad_ext (S_ext a) a (E a) (Ep a) (v a) (vp a) (gam a) (gamp a) (1 / F a) := by
      linarith
    have hA_nn : 0 ≤ A_dual_ext (S_ext a) (E a) (v a) := by
      unfold A_dual_ext
      have hSa := hS_nn a ha; have hEa := hE_pos a ha; positivity
    have hr_mem : 1 / F a ∈ Icc (1 / (1 + BF)) (1 / (1 - BF)) :=
      ⟨one_div_le_one_div_of_le (hF_pos a ha) (hF_band a ha).2,
       one_div_le_one_div_of_le (by linarith) (hF_band a ha).1⟩
    have hq_le := cardP_quadMax_le
                    (B := B_dual_ext a (E a) (Ep a) (v a) (vp a) (gam a) (gamp a))
                    (K0 := K0_dual_ext a (E a) (Ep a) (v a) (vp a) (gam a) (gamp a))
                    hA_nn hr_le hr_mem
    have hM := hM_ge a ha
    dsimp [I_quad_ext] at hpt
    linarith
  rw [intervalIntegral.integral_add hdPhi_int hM_int, hFTC, hPhi_zero, zero_add] at hnn
  exact hnn

#print axioms cardP_general_enthalpy_identity
#print axioms cardP_F1_external_cancellation
#print axioms cardP_residual_sandwich
#print axioms cardP_E_band_sandwich
#print axioms cardP_Dpos_compatible
#print axioms cardP_F1_compact_pointwise
#print axioms cardP_F1_band_integrand_le
#print axioms cardP_F1_band_exclusion_theorem
#print axioms cardP_F1_band_exclusion_3piece
#print axioms cardP_general_enthalpy_M_obstruction

end CardPProof
