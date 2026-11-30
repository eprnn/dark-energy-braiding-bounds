import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace QHistory

open Set MeasureTheory

noncomputable def step (s center z : ℝ) : ℝ :=
  (1 + Real.tanh ((z - center) / s)) / 2

theorem step_logistic (s center z : ℝ) :
    step s center z = 1 / (1 + Real.exp (-2 * ((z - center) / s))) := by
  unfold step
  let x := (z - center) / s
  change (1 + Real.tanh x) / 2 = 1 / (1 + Real.exp (-2 * x))
  have hexp : Real.exp (-2 * x) = (Real.exp x)⁻¹ * (Real.exp x)⁻¹ := by
    rw [show -2 * x = -x + -x by ring, Real.exp_add, Real.exp_neg]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, hexp, Real.exp_neg]
  have he : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have hh : Real.exp x + (Real.exp x)⁻¹ ≠ 0 := by positivity
  have hp : 1 + (Real.exp x)⁻¹ * (Real.exp x)⁻¹ ≠ 0 := by positivity
  field_simp [he, hh, hp]
  ring

theorem continuous_step (s center : ℝ) : Continuous (step s center) := by
  change Continuous (fun z => step s center z)
  simp_rw [step_logistic]
  exact continuous_const.div (by fun_prop) (fun _ => by positivity)

theorem step_between (s center z : ℝ) : 0 ≤ step s center z ∧ step s center z ≤ 1 := by
  rw [step_logistic]
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity)).2
    linarith only [Real.exp_pos (-2 * ((z - center) / s))]

theorem step_antitone_center {s c d z : ℝ} (hs : 0 < s) (hcd : c ≤ d) :
    step s d z ≤ step s c z := by
  rw [step_logistic, step_logistic]
  apply one_div_le_one_div_of_le (by positivity)
  apply add_le_add_left
  apply Real.exp_le_exp.mpr
  have hd : (z - d) / s ≤ (z - c) / s :=
    div_le_div_of_nonneg_right (by linarith only [hcd]) hs.le
  linarith only [hd]

structure BinGeometry where
  width : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ

noncomputable def cardQBins : BinGeometry := ⟨1 / 50, 7 / 10, 7 / 5, 21 / 10, 10⟩

noncomputable def smoothBins (g : BinGeometry) (w0 w1 w2 w3 w4 z : ℝ) : ℝ :=
  w0 + (w1 - w0) * step g.width g.c1 z + (w2 - w1) * step g.width g.c2 z +
    (w3 - w2) * step g.width g.c3 z + (w4 - w3) * step g.width g.c4 z

noncomputable def cardQSmooth (w0 w1 w2 w3 z : ℝ) : ℝ :=
  smoothBins cardQBins w0 w1 w2 w3 (-1) z

theorem smooth_plateau_basis (g : BinGeometry) (w0 w1 w2 w3 w4 z : ℝ) :
    let L1 := step g.width g.c1 z
    let L2 := step g.width g.c2 z
    let L3 := step g.width g.c3 z
    let L4 := step g.width g.c4 z
    smoothBins g w0 w1 w2 w3 w4 z =
      (1 - L1) * w0 + (L1 - L2) * w1 + (L2 - L3) * w2 + (L3 - L4) * w3 + L4 * w4 := by
  dsimp [smoothBins]
  ring

theorem smooth_basis_convex {g : BinGeometry} (hs : 0 < g.width)
    (h12 : g.c1 ≤ g.c2) (h23 : g.c2 ≤ g.c3) (h34 : g.c3 ≤ g.c4) (z : ℝ) :
    let L1 := step g.width g.c1 z
    let L2 := step g.width g.c2 z
    let L3 := step g.width g.c3 z
    let L4 := step g.width g.c4 z
    0 ≤ 1 - L1 ∧ 0 ≤ L1 - L2 ∧ 0 ≤ L2 - L3 ∧ 0 ≤ L3 - L4 ∧ 0 ≤ L4 ∧
      (1 - L1) + (L1 - L2) + (L2 - L3) + (L3 - L4) + L4 = 1 := by
  dsimp
  exact ⟨sub_nonneg.mpr (step_between g.width g.c1 z).2,
    sub_nonneg.mpr (step_antitone_center hs h12),
    sub_nonneg.mpr (step_antitone_center hs h23),
    sub_nonneg.mpr (step_antitone_center hs h34),
    (step_between g.width g.c4 z).1, by ring⟩

theorem cardQ_basis_convex (z : ℝ) :
    let L1 := step cardQBins.width cardQBins.c1 z
    let L2 := step cardQBins.width cardQBins.c2 z
    let L3 := step cardQBins.width cardQBins.c3 z
    let L4 := step cardQBins.width cardQBins.c4 z
    0 ≤ 1 - L1 ∧ 0 ≤ L1 - L2 ∧ 0 ≤ L2 - L3 ∧ 0 ≤ L3 - L4 ∧ 0 ≤ L4 ∧
      (1 - L1) + (L1 - L2) + (L2 - L3) + (L3 - L4) + L4 = 1 :=
  smooth_basis_convex (by norm_num [cardQBins]) (by norm_num [cardQBins])
    (by norm_num [cardQBins]) (by norm_num [cardQBins]) z

theorem continuous_smoothBins (g : BinGeometry) (w0 w1 w2 w3 w4 : ℝ) :
    Continuous (smoothBins g w0 w1 w2 w3 w4) := by
  unfold smoothBins
  have h1 := continuous_step g.width g.c1
  have h2 := continuous_step g.width g.c2
  have h3 := continuous_step g.width g.c3
  have h4 := continuous_step g.width g.c4
  fun_prop

noncomputable def logDensityZ (w : ℝ → ℝ) (z : ℝ) : ℝ :=
  3 * ∫ t in 0..z, (1 + w t) / (1 + t)

noncomputable def stepIntegral (s c z : ℝ) : ℝ :=
  ∫ t in 0..z, step s c t / (1 + t)

private theorem integrable_redshift_kernel {z : ℝ} (hz : 0 ≤ z)
    {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun t => f t / (1 + t)) volume 0 z := by
  have hd : ContinuousOn (fun t : ℝ => 1 + t) (Icc 0 z) := by fun_prop
  exact (hf.continuousOn.div hd (fun t ht => by linarith only [ht.1])).intervalIntegrable_of_Icc hz

private theorem redshift_inverse_integral {z : ℝ} (hz : 0 ≤ z) :
    (∫ t in 0..z, 1 / (1 + t)) = Real.log (1 + z) := by
  have hc : ContinuousOn (fun t : ℝ => Real.log (1 + t)) (Icc 0 z) :=
    Real.continuousOn_log.comp (by fun_prop) (fun t ht => by
      change 1 + t ≠ 0
      linarith only [ht.1])
  have hd : ∀ t ∈ Ioo (0 : ℝ) z,
      HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
    intro t ht
    have hne : (1 : ℝ) + t ≠ 0 := by linarith only [ht.1]
    simpa only [one_div, mul_one] using
      (Real.hasDerivAt_log hne).comp t ((hasDerivAt_id t).const_add 1)
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz hc hd
    (integrable_redshift_kernel hz (continuous_const (y := (1 : ℝ))))

/-- The four step integrals depend on the geometry alone. -/
theorem smooth_logDensity_basis {z : ℝ} (hz : 0 ≤ z) (g : BinGeometry)
    (w0 w1 w2 w3 w4 : ℝ) :
    logDensityZ (smoothBins g w0 w1 w2 w3 w4) z =
      3 * ((1 + w0) * Real.log (1 + z) + (w1 - w0) * stepIntegral g.width g.c1 z +
        (w2 - w1) * stepIntegral g.width g.c2 z + (w3 - w2) * stepIntegral g.width g.c3 z +
        (w4 - w3) * stepIntegral g.width g.c4 z) := by
  let f0 : ℝ → ℝ := fun t => (1 + w0) * (1 / (1 + t))
  let f1 : ℝ → ℝ := fun t => (w1 - w0) * (step g.width g.c1 t / (1 + t))
  let f2 : ℝ → ℝ := fun t => (w2 - w1) * (step g.width g.c2 t / (1 + t))
  let f3 : ℝ → ℝ := fun t => (w3 - w2) * (step g.width g.c3 t / (1 + t))
  let f4 : ℝ → ℝ := fun t => (w4 - w3) * (step g.width g.c4 t / (1 + t))
  have hi0 : IntervalIntegrable f0 volume 0 z :=
    (integrable_redshift_kernel hz (continuous_const (y := (1 : ℝ)))).const_mul _
  have hi1 : IntervalIntegrable f1 volume 0 z :=
    (integrable_redshift_kernel hz (continuous_step g.width g.c1)).const_mul _
  have hi2 : IntervalIntegrable f2 volume 0 z :=
    (integrable_redshift_kernel hz (continuous_step g.width g.c2)).const_mul _
  have hi3 : IntervalIntegrable f3 volume 0 z :=
    (integrable_redshift_kernel hz (continuous_step g.width g.c3)).const_mul _
  have hi4 : IntervalIntegrable f4 volume 0 z :=
    (integrable_redshift_kernel hz (continuous_step g.width g.c4)).const_mul _
  have hcongr : (∫ t in 0..z, (1 + smoothBins g w0 w1 w2 w3 w4 t) / (1 + t)) =
      ∫ t in 0..z, f0 t + f1 t + f2 t + f3 t + f4 t := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [smoothBins, f0, f1, f2, f3, f4]
    ring
  unfold logDensityZ
  rw [hcongr, intervalIntegral.integral_add (((hi0.add hi1).add hi2).add hi3) hi4,
    intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3,
    intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1]
  simp only [f0, f1, f2, f3, f4, intervalIntegral.integral_const_mul,
    redshift_inverse_integral hz, stepIntegral]

theorem logDensityZ_derivative {w : ℝ → ℝ} (hw : Continuous w) {z : ℝ}
    (hz : 0 ≤ z) :
    HasDerivAt (logDensityZ w) (3 * ((1 + w z) / (1 + z))) z := by
  let f : ℝ → ℝ := fun t => (1 + w t) / (1 + t)
  have hn : Continuous (fun t => 1 + w t) := continuous_const.add hw
  have hd : Continuous (fun t : ℝ => 1 + t) := continuous_const.add continuous_id
  have hmeas : Measurable f := hn.measurable.div hd.measurable
  have hc : ContinuousAt f z := hn.continuousAt.div hd.continuousAt (by linarith)
  have hder := intervalIntegral.integral_hasDerivAt_right (integrable_redshift_kernel hz hn)
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hc
  exact hder.const_mul 3

noncomputable def redshift (a : ℝ) : ℝ := a⁻¹ - 1

noncomputable def densityFromZ (w : ℝ → ℝ) (a : ℝ) : ℝ :=
  Real.exp (logDensityZ w (redshift a))

theorem densityFromZ_normalized (w : ℝ → ℝ) : densityFromZ w 1 = 1 := by
  simp [densityFromZ, redshift, logDensityZ]

theorem densityFromZ_positive (w : ℝ → ℝ) (a : ℝ) : 0 < densityFromZ w a :=
  Real.exp_pos _

theorem logDensityZ_scale_derivative {w : ℝ → ℝ} (hw : Continuous w) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) :
    HasDerivAt (fun t => logDensityZ w (redshift t)) (-3 * (1 + w (redshift a)) / a) a := by
  have haInv : (1 : ℝ) ≤ a⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ ha).2 (by simpa only [one_mul] using ha1)
  have hz : 0 ≤ redshift a := sub_nonneg.mpr haInv
  have hza : 1 + redshift a = a⁻¹ := by unfold redshift; ring
  have hr : HasDerivAt redshift (-(a ^ 2)⁻¹) a := (hasDerivAt_inv ha.ne').sub_const 1
  have h := (logDensityZ_derivative hw hz).comp a hr
  convert h using 1
  rw [hza]
  field_simp [ha.ne']

theorem densityFromZ_conservation {w : ℝ → ℝ} (hw : Continuous w) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) :
    HasDerivAt (densityFromZ w) (-3 * (1 + w (redshift a)) * densityFromZ w a / a) a := by
  have h := (logDensityZ_scale_derivative hw ha ha1).exp
  convert h using 1
  unfold densityFromZ
  ring

/-! Scale-factor conservation. -/

noncomputable def logDensityA (w : ℝ → ℝ) (a : ℝ) : ℝ :=
  3 * ∫ t in a..1, (1 + w t) / t

noncomputable def densityA (w : ℝ → ℝ) (a : ℝ) : ℝ := Real.exp (logDensityA w a)

theorem densityA_positive (w : ℝ → ℝ) (a : ℝ) : 0 < densityA w a :=
  Real.exp_pos _

theorem densityA_normalized (w : ℝ → ℝ) : densityA w 1 = 1 := by
  simp [densityA, logDensityA]

theorem log_densityA (w : ℝ → ℝ) (a : ℝ) : Real.log (densityA w a) = logDensityA w a :=
  Real.log_exp _

private theorem integrable_scale_kernel {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r)
    {w : ℝ → ℝ} (hw : Continuous w) :
    IntervalIntegrable (fun t => (1 + w t) / t) volume l r := by
  have hc : ContinuousOn (fun t => (1 + w t) / t) (Icc l r) :=
    (continuous_const.add hw).continuousOn.div continuous_id.continuousOn
      (fun t ht => (hl.trans_le ht.1).ne')
  exact hc.intervalIntegrable_of_Icc hlr

theorem densityA_conservation {w : ℝ → ℝ} (hw : Continuous w) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) :
    HasDerivAt (densityA w) (-3 * (1 + w a) * densityA w a / a) a := by
  let f : ℝ → ℝ := fun t => (1 + w t) / t
  have hf : IntervalIntegrable f volume a 1 := integrable_scale_kernel ha ha1 hw
  have hmeas : Measurable f := (continuous_const.add hw).measurable.div measurable_id
  have hc : ContinuousAt f a :=
    (continuous_const.add hw).continuousAt.div continuousAt_id ha.ne'
  have hder := intervalIntegral.integral_hasDerivAt_left hf
    (hmeas.stronglyMeasurable.stronglyMeasurableAtFilter) hc
  have he := (hder.const_mul (3 : ℝ)).exp
  convert he using 1
  unfold densityA logDensityA
  dsimp [f]
  ring

def affine (c m a : ℝ) : ℝ := c + m * a

noncomputable def affineSpan (c m l r : ℝ) : ℝ :=
  (1 + c) * Real.log (r / l) + m * (r - l)

/-- Exact log-conservation segment with affine equation of state. -/
theorem affine_integral (c m : ℝ) {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) :
    (∫ t in l..r, (1 + affine c m t) / t) = affineSpan c m l r := by
  let F : ℝ → ℝ := fun t => (1 + c) * Real.log t + m * t
  have hct : ContinuousOn (fun t : ℝ => Real.log t) (Icc l r) :=
    Real.continuousOn_log.mono (fun t ht => (hl.trans_le ht.1).ne')
  have hF : ContinuousOn F (Icc l r) :=
    (continuousOn_const.mul hct).add (continuous_const.mul continuous_id).continuousOn
  have hd : ∀ t ∈ Ioo l r, HasDerivAt F ((1 + affine c m t) / t) t := by
    intro t ht
    have ht0 : t ≠ 0 := (hl.trans ht.1).ne'
    have hh := ((Real.hasDerivAt_log ht0).const_mul (1 + c)).add
      ((hasDerivAt_id t).const_mul m)
    convert hh using 1
    unfold affine
    field_simp [ht0]
    ring
  have hi := integrable_scale_kernel hl hlr (w := affine c m) (by unfold affine; fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr hF hd hi]
  unfold affineSpan F
  rw [Real.log_div (hl.trans_le hlr).ne' hl.ne']
  ring

def flex2 (wn w0 : ℝ) : ℝ → ℝ := affine wn (w0 - wn)

theorem flex2_logDensity (wn w0 : ℝ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    logDensityA (flex2 wn w0) a = 3 * affineSpan wn (w0 - wn) a 1 := by
  unfold logDensityA flex2
  rw [affine_integral wn (w0 - wn) ha ha1]

noncomputable def leftSlope (k wn wk : ℝ) : ℝ := (wk - wn) / k

noncomputable def rightSlope (k wk w0 : ℝ) : ℝ := (w0 - wk) / (1 - k)

noncomputable def rightIntercept (k wk w0 : ℝ) : ℝ := wk - rightSlope k wk w0 * k

noncomputable def flex3 (k wn wk w0 a : ℝ) : ℝ :=
  if a ≤ k then affine wn (leftSlope k wn wk) a
  else affine (rightIntercept k wk w0) (rightSlope k wk w0) a

theorem flex3_join {k : ℝ} (hk : 0 < k) (wn wk w0 : ℝ) :
    affine wn (leftSlope k wn wk) k = wk ∧
      affine (rightIntercept k wk w0) (rightSlope k wk w0) k = wk := by
  constructor
  · unfold affine leftSlope
    rw [div_mul_cancel₀ _ hk.ne']
    ring
  · unfold affine rightIntercept
    ring

theorem flex3_endpoints {k : ℝ} (hk : 0 < k) (hk1 : k < 1) (wn wk w0 : ℝ) :
    flex3 k wn wk w0 0 = wn ∧ flex3 k wn wk w0 k = wk ∧ flex3 k wn wk w0 1 = w0 := by
  refine ⟨by simp [flex3, affine, hk.le], by simpa [flex3] using (flex3_join hk wn wk w0).1, ?_⟩
  rw [flex3, if_neg (not_le_of_gt hk1)]
  unfold affine rightIntercept rightSlope
  field_simp [sub_ne_zero.mpr hk1.ne']
  ring

theorem continuous_flex3 {k : ℝ} (hk : 0 < k) (wn wk w0 : ℝ) :
    Continuous (flex3 k wn wk w0) := by
  unfold flex3
  have hl : Continuous (affine wn (leftSlope k wn wk)) := by unfold affine; fun_prop
  have hr : Continuous (affine (rightIntercept k wk w0) (rightSlope k wk w0)) := by
    unfold affine
    fun_prop
  exact hl.if_le hr continuous_id continuous_const (fun x hx => by
    subst x
    exact (flex3_join hk wn wk w0).1.trans (flex3_join hk wn wk w0).2.symm)

private theorem flex3_eq_right {k a : ℝ} (hk : 0 < k) (ha : k ≤ a) (wn wk w0 : ℝ) :
    flex3 k wn wk w0 a = affine (rightIntercept k wk w0) (rightSlope k wk w0) a := by
  rcases lt_or_eq_of_le ha with h | rfl
  · simp [flex3, not_le_of_gt h]
  · rw [flex3, if_pos le_rfl]
    exact (flex3_join hk wn wk w0).1.trans (flex3_join hk wn wk w0).2.symm

theorem flex3_logDensity_right {k a : ℝ} (hk : 0 < k) (hka : k ≤ a) (ha1 : a ≤ 1)
    (wn wk w0 : ℝ) :
    logDensityA (flex3 k wn wk w0) a =
      3 * affineSpan (rightIntercept k wk w0) (rightSlope k wk w0) a 1 := by
  unfold logDensityA
  congr 1
  calc
    (∫ t in a..1, (1 + flex3 k wn wk w0 t) / t) =
        ∫ t in a..1, (1 + affine (rightIntercept k wk w0) (rightSlope k wk w0) t) / t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ha1]
      intro t ht
      dsimp only
      rw [flex3_eq_right hk (hka.trans ht.1)]
    _ = _ := affine_integral _ _ (hk.trans_le hka) ha1

theorem flex3_logDensity_left {k a : ℝ} (ha : 0 < a) (hak : a ≤ k) (hk1 : k ≤ 1)
    (wn wk w0 : ℝ) :
    logDensityA (flex3 k wn wk w0) a =
      3 * (affineSpan wn (leftSlope k wn wk) a k +
        affineSpan (rightIntercept k wk w0) (rightSlope k wk w0) k 1) := by
  have hk : 0 < k := ha.trans_le hak
  have hw := continuous_flex3 hk wn wk w0
  have hiL := integrable_scale_kernel ha hak hw
  have hiR := integrable_scale_kernel hk hk1 hw
  have hL : (∫ t in a..k, (1 + flex3 k wn wk w0 t) / t) =
      affineSpan wn (leftSlope k wn wk) a k := by
    rw [← affine_integral wn (leftSlope k wn wk) ha hak]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hak]
    intro t ht
    dsimp only
    rw [flex3, if_pos ht.2]
  have hR : (∫ t in k..1, (1 + flex3 k wn wk w0 t) / t) =
      affineSpan (rightIntercept k wk w0) (rightSlope k wk w0) k 1 := by
    rw [← affine_integral (rightIntercept k wk w0) (rightSlope k wk w0) hk hk1]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hk1]
    intro t ht
    dsimp only
    rw [flex3_eq_right hk ht.1]
  unfold logDensityA
  rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR, hL, hR]

theorem flex3_logDensity_formula {k a : ℝ}
    (hk : 0 < k) (hk1 : k < 1) (ha : 0 < a) (ha1 : a ≤ 1) (wn wk w0 : ℝ) :
    logDensityA (flex3 k wn wk w0) a =
      3 * (affineSpan (rightIntercept k wk w0) (rightSlope k wk w0) (max a k) 1 +
        if a < k then affineSpan wn (leftSlope k wn wk) a k else 0) := by
  rcases lt_or_ge a k with h | h
  · rw [max_eq_right h.le, if_pos h, flex3_logDensity_left ha h.le hk1.le]
    ring
  · rw [max_eq_left h, if_neg (not_lt_of_ge h), add_zero,
      flex3_logDensity_right hk h ha1]

/-- The density is differentiable at the knot because the actual history is
continuous there, even when the two slopes of the history differ. -/
theorem flex3_density_conservation {k a : ℝ} (hk : 0 < k) (ha : 0 < a) (ha1 : a ≤ 1)
    (wn wk w0 : ℝ) :
    HasDerivAt (densityA (flex3 k wn wk w0))
      (-3 * (1 + flex3 k wn wk w0 a) * densityA (flex3 k wn wk w0) a / a) a :=
  densityA_conservation (continuous_flex3 hk wn wk w0) ha ha1

#print axioms step_logistic
#print axioms smooth_plateau_basis
#print axioms cardQ_basis_convex
#print axioms smooth_logDensity_basis
#print axioms densityFromZ_conservation
#print axioms densityA_conservation
#print axioms affine_integral
#print axioms flex2_logDensity
#print axioms flex3_endpoints
#print axioms flex3_logDensity_formula
#print axioms flex3_density_conservation

end QHistory
