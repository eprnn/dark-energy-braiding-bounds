import LocalEnthalpy
import PositiveCanonical

namespace CubicCorollaries

/-- The response normalization is the independent massless high-wavenumber
quasi-static input. The sign of braiding is supplied by the W theorem. -/
theorem response_identity {b u h q r μ : ℝ}
    (identity : q = 10 * b + 3 * u - b ^ 2 / 2 - 2 * h)
    (hu : u ≤ 0) (hh : 0 ≤ h) (hq : 0 < q)
    (ratio : r = |b| / q) (response : μ = 1 + b ^ 2 / (2 * q)) :
    10 * r = μ + (2 * h - 3 * u) / q := by
  have hb := LocalEnthalpy.braiding_pos identity hu hh hq
  rw [ratio, abs_of_pos hb, response]
  field_simp [hq.ne']
  linarith only [identity]

theorem response_ratio_lower {b u h q r μ : ℝ}
    (identity : q = 10 * b + 3 * u - b ^ 2 / 2 - 2 * h)
    (hu : u ≤ 0) (hh : 0 ≤ h) (hq : 0 < q)
    (ratio : r = |b| / q) (response : μ = 1 + b ^ 2 / (2 * q)) :
    μ / 10 ≤ r := by
  have hCorrection : 0 ≤ (2 * h - 3 * u) / q := by
    exact div_nonneg (by linarith only [hu, hh]) hq.le
  linarith only [response_identity identity hu hh hq ratio response, hCorrection]

/-- From the released definitions and `s = vdot/(H*v)` at a rolling point. -/
theorem cubic_J_eq_b_mul_s {γ M H v vdot : ℝ} (hM : M ≠ 0) (hH : H ≠ 0) (hv : v ≠ 0) :
    LocalEnthalpy.JValue γ M H v vdot =
      LocalEnthalpy.bValue γ M H v * (vdot / (H * v)) := by
  unfold LocalEnthalpy.JValue LocalEnthalpy.bValue
  field_simp [hM, hH, hv]

/-- Both formulas are derived from the independent source enthalpy and
kinetic identities, without treating either target formula as an input. -/
theorem crossing_roll_and_speed {b u h J q D s cs2 r : ℝ}
    (enthalpy : h = u + 3 * b - J) (source : J = b * s) (crossing : h = 0)
    (gradient : q = 10 * b + 3 * u - b ^ 2 / 2 - 2 * h)
    (kinetic : D = u + 6 * b + 3 * b ^ 2 / 2)
    (sound : cs2 = q / D) (ratio : r = |b| / q) (hb : 0 < b) (hq : 0 < q) :
    0 < r ∧ s = (1 / r - 1 + b / 2) / 3 ∧ cs2 = 3 / (1 + (8 + 5 * b) * r) := by
  have hCrossing := PositiveCanonical.numerator_at_enthalpy_zero gradient crossing
  have hr : 0 < r := by rw [ratio, abs_of_pos hb]; exact div_pos hb hq
  have hInv : 1 / r = q / b := by
    rw [ratio, abs_of_pos hb, one_div, inv_div]
  have hRoll : q / b = 3 * s + 1 - b / 2 :=
    (div_eq_iff hb.ne').2 (by linarith only [hCrossing, enthalpy, crossing, source])
  have hKinetic : 3 * D = q + (8 + 5 * b) * b := by linarith only [kinetic, hCrossing]
  have hD : 0 < D := by
    have hbTerm : 0 < (8 + 5 * b) * b := by positivity
    linarith only [hKinetic, hq, hbTerm]
  have hRatioProd : q * r = b := by
    rw [ratio, abs_of_pos hb]
    field_simp [hq.ne']
  have hKineticRatio : D * 3 = q * (1 + (8 + 5 * b) * r) := by
    calc
      D * 3 = q + (8 + 5 * b) * b := by linarith only [hKinetic]
      _ = q + (8 + 5 * b) * (q * r) := by rw [hRatioProd]
      _ = _ := by ring
  have hDenom : 0 < 1 + (8 + 5 * b) * r := by positivity
  refine ⟨hr, ?_, ?_⟩
  · rw [hInv, hRoll]
    ring
  · rw [sound]
    apply (div_eq_div_iff hD.ne' hDenom.ne').2
    linarith only [hKineticRatio]

/-- The exact speed lower bound is slightly stronger than the printed decimal. -/
theorem capped_regular_crossing_bounds {b u h J q D s cs2 r : ℝ}
    (enthalpy : h = u + 3 * b - J) (source : J = b * s) (crossing : h = 0)
    (gradient : q = 10 * b + 3 * u - b ^ 2 / 2 - 2 * h)
    (kinetic : D = u + 6 * b + 3 * b ^ 2 / 2)
    (sound : cs2 = q / D) (ratio : r = |b| / q) (hb : 0 < b) (hq : 0 < q)
    (regular : b < 2) (cap : r ≤ 1 / 25) :
    8 < s ∧ (75 / 43 : ℝ) < cs2 ∧ (87 / 50 : ℝ) < cs2 := by
  obtain ⟨hr, hs, hcs⟩ := crossing_roll_and_speed enthalpy source crossing gradient kinetic sound ratio hb hq
  have hInv : (25 : ℝ) ≤ 1 / r := (le_div_iff₀ hr).2 (by linarith only [cap])
  have hDenom : 0 < 1 + (8 + 5 * b) * r := by positivity
  have hDenomMax : 1 + (8 + 5 * b) * r < 43 / 25 := by
    have hscale : 8 + 5 * b < 18 := by linarith only [regular]
    linarith only [mul_lt_mul_of_pos_right hscale hr, cap]
  have hSpeed : (75 / 43 : ℝ) < cs2 := by
    rw [hcs, lt_div_iff₀ hDenom]
    linarith only [hDenomMax]
  exact ⟨by linarith only [hs, hInv, hb], hSpeed, lt_trans (by norm_num) hSpeed⟩

end CubicCorollaries
