import LocalEnthalpy
import Mathlib.Data.Real.Sqrt

/-! Enthalpy-dependent strengthening developed by Claude Fable 5.2.
The variable `h` denotes normalized scalar enthalpy. -/

namespace FableCorollary

theorem completed_square {b u h q : ℝ}
    (identity : q = 10 * b + 3 * u - b ^ 2 / 2 - 2 * h) (hh : 0 ≤ h) :
    (10 - 2 * Real.sqrt h) * b - q = (b - 2 * Real.sqrt h) ^ 2 / 2 - 3 * u := by
  nlinarith only [identity, Real.sq_sqrt hh]

theorem enthalpy_ratio_bound {b u h q : ℝ}
    (identity : q = 10 * b + 3 * u - b ^ 2 / 2 - 2 * h)
    (hu : u ≤ 0) (hh : 0 ≤ h) (hq : 0 < q) :
    h < 25 ∧ 0 < 10 - 2 * Real.sqrt h ∧
      1 / (10 - 2 * Real.sqrt h) ≤ |b| / q := by
  have hb := LocalEnthalpy.braiding_pos identity hu hh hq
  have hle : q ≤ (10 - 2 * Real.sqrt h) * b := by
    have hdiff := completed_square identity hh
    linarith only [hdiff, hu, sq_nonneg (b - 2 * Real.sqrt h)]
  have hproduct : 0 < (10 - 2 * Real.sqrt h) * b := hq.trans_le hle
  have hd := pos_of_mul_pos_left hproduct hb.le
  have hsqrt : Real.sqrt h < 5 := by linarith only [hd]
  have hlt := (Real.sqrt_lt hh (by norm_num : (0 : ℝ) ≤ 5)).1 hsqrt
  refine ⟨by norm_num at hlt ⊢; exact hlt, hd, ?_⟩
  rw [abs_of_pos hb, div_le_div_iff₀ hd hq, one_mul, mul_comm b]
  exact hle

theorem enthalpy_ratio_equality {b u h q : ℝ}
    (identity : q = 10 * b + 3 * u - b ^ 2 / 2 - 2 * h)
    (hu : u ≤ 0) (hh : 0 ≤ h) (hq : 0 < q) :
    |b| / q = 1 / (10 - 2 * Real.sqrt h) ↔ u = 0 ∧ b = 2 * Real.sqrt h := by
  have hb := LocalEnthalpy.braiding_pos identity hu hh hq
  have hd := (enthalpy_ratio_bound identity hu hh hq).2.1
  have hdiff := completed_square identity hh
  rw [abs_of_pos hb, div_eq_div_iff hq.ne' hd.ne', one_mul, mul_comm b]
  constructor
  · intro heq
    have hs : (b - 2 * Real.sqrt h) ^ 2 = 0 := by
      linarith only [hdiff, heq, hu, sq_nonneg (b - 2 * Real.sqrt h)]
    have hz : b - 2 * Real.sqrt h = 0 := pow_eq_zero hs
    exact ⟨by linarith only [hdiff, heq, hs], sub_eq_zero.mp hz⟩
  · rintro ⟨rfl, hbeq⟩
    have hz : b - 2 * Real.sqrt h = 0 := sub_eq_zero.mpr hbeq
    simpa only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, mul_zero, sub_zero,
      sub_eq_zero] using hdiff

/-- The baseline is strict even when h vanishes, where the improved
non-strict lower bound specializes to the baseline value. -/
theorem zero_enthalpy_strict_ratio {b u q : ℝ}
    (identity : q = 10 * b + 3 * u - b ^ 2 / 2) (hu : u ≤ 0) (hq : 0 < q) :
    1 / 10 < |b| / q := by
  have full : q = 10 * b + 3 * u - b ^ 2 / 2 - 2 * (0 : ℝ) := by simpa using identity
  exact LocalEnthalpy.strict_ratio full hu le_rfl hq

end FableCorollary
