import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pointwise consequences of the prescribed constant-cubic, linear canonical
kinetic identities at zero scalar enthalpy. The source identities, including
the specific expression for `D`, are supplied as premises. -/

namespace PositiveCanonical

theorem rolling_u_positive {α v M H : ℝ}
    (hα : 0 < α) (hv : v ≠ 0) (hM : M ≠ 0) (hH : H ≠ 0) :
    0 < α * v ^ 2 / (M ^ 2 * H ^ 2) := by positivity

theorem numerator_at_enthalpy_zero {b u h q : ℝ}
    (identity : q = 10 * b + 3 * u - b ^ 2 / 2 - 2 * h) (hh : h = 0) :
    q = 3 * u + 10 * b - b ^ 2 / 2 := by
  rw [identity, hh]
  ring

theorem speed_le_one_iff {q D : ℝ} (hD : 0 < D) : q / D ≤ 1 ↔ q ≤ D := by
  rw [div_le_iff₀ hD, one_mul]

theorem speed_bounds {b u q D : ℝ}
    (numerator : q = 3 * u + 10 * b - b ^ 2 / 2)
    (kinetic : D = u + 6 * b + 3 * b ^ 2 / 2)
    (speed : q ≤ D) : u ≤ b ^ 2 - 2 * b ∧ q ≤ (5 / 2 : ℝ) * b ^ 2 + 4 * b := by
  have hu : u ≤ b ^ 2 - 2 * b := by linarith only [numerator, kinetic, speed]
  exact ⟨hu, by linarith only [numerator, hu]⟩

theorem forbidden_interval {b u q D : ℝ}
    (numerator : q = 3 * u + 10 * b - b ^ 2 / 2)
    (kinetic : D = u + 6 * b + 3 * b ^ 2 / 2)
    (hu : 0 < u) (hq : 0 < q) (speed : q ≤ D) :
    b < -(8 / 5 : ℝ) ∨ 2 < b := by
  obtain ⟨u_max, q_max⟩ := speed_bounds numerator kinetic speed
  by_cases hb : b < -(8 / 5 : ℝ)
  · exact Or.inl hb
  right
  by_contra! hb2
  by_cases hb0 : 0 ≤ b
  · have h := mul_nonpos_of_nonneg_of_nonpos hb0 (sub_nonpos.mpr hb2)
    linarith only [h, hu, u_max]
  · have hp : 0 ≤ (5 / 2 : ℝ) * b + 4 := by linarith only [le_of_not_gt hb]
    have h := mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge hb0)) hp
    linarith only [h, hq, q_max]

theorem speed_gt_one_on_forbidden_interval {b u q D : ℝ}
    (numerator : q = 3 * u + 10 * b - b ^ 2 / 2)
    (kinetic : D = u + 6 * b + 3 * b ^ 2 / 2)
    (hu : 0 < u) (hq : 0 < q) (hD : 0 < D) (hl : -(8 / 5 : ℝ) ≤ b) (hr : b ≤ 2) :
    1 < q / D := by
  by_contra! hs
  rcases forbidden_interval numerator kinetic hu hq ((speed_le_one_iff hD).1 hs) with h | h
  · exact (not_lt_of_ge hl) h
  · exact (not_lt_of_ge hr) h

theorem regular_ratio_lower {b u q D : ℝ}
    (numerator : q = 3 * u + 10 * b - b ^ 2 / 2)
    (kinetic : D = u + 6 * b + 3 * b ^ 2 / 2)
    (hu : 0 < u) (hq : 0 < q) (speed : q ≤ D) (regular : b < 2) :
    b < -(8 / 5 : ℝ) ∧ 0 < (5 / 2 : ℝ) * (-b) - 4 ∧
      1 / ((5 / 2 : ℝ) * (-b) - 4) ≤ |b| / q := by
  have hb := (forbidden_interval numerator kinetic hu hq speed).resolve_right
    (not_lt_of_ge regular.le)
  have hb0 : b < 0 := by linarith only [hb]
  have hd : 0 < (5 / 2 : ℝ) * (-b) - 4 := by linarith only [hb]
  have q_max := (speed_bounds numerator kinetic speed).2
  refine ⟨hb, hd, ?_⟩
  rw [abs_of_neg hb0, div_le_div_iff₀ hd hq, one_mul]
  linarith only [q_max]

theorem cap_amplitude_bound {b u q D R : ℝ}
    (numerator : q = 3 * u + 10 * b - b ^ 2 / 2)
    (kinetic : D = u + 6 * b + 3 * b ^ 2 / 2)
    (hu : 0 < u) (hq : 0 < q) (speed : q ≤ D) (regular : b < 2)
    (cap : |b| ≤ R * q) : 0 < R ∧ b ≤ -(2 / 5 : ℝ) * (4 + 1 / R) := by
  obtain ⟨_, hd, hratio⟩ := regular_ratio_lower numerator kinetic hu hq speed regular
  have hpos : 0 < 1 / ((5 / 2 : ℝ) * (-b) - 4) := one_div_pos.mpr hd
  have hratio_cap : |b| / q ≤ R := (div_le_iff₀ hq).2 cap
  have hR_min := hratio.trans hratio_cap
  have hR : 0 < R := hpos.trans_le hR_min
  have times_min := (div_le_iff₀ hd).1 hR_min
  have times_min' : 1 ≤ ((5 / 2 : ℝ) * (-b) - 4) * R := by
    rw [mul_comm]
    exact times_min
  have h := (div_le_iff₀ hR).2 times_min'
  exact ⟨hR, by linarith only [h]⟩

/-- At equality in the amplitude bound, the allowed speed inequality saturates. -/
theorem cap_bound_equality_speed {b u q D R : ℝ}
    (numerator : q = 3 * u + 10 * b - b ^ 2 / 2)
    (kinetic : D = u + 6 * b + 3 * b ^ 2 / 2)
    (hu : 0 < u) (hq : 0 < q) (speed : q ≤ D) (regular : b < 2)
    (cap : |b| ≤ R * q) (attained : b = -(2 / 5 : ℝ) * (4 + 1 / R)) : q = D := by
  have hb := (regular_ratio_lower numerator kinetic hu hq speed regular).1
  have hb0 : b < 0 := by linarith only [hb]
  have hR := (cap_amplitude_bound numerator kinetic hu hq speed regular cap).1
  have hnorm : (5 / 2 : ℝ) * (-b) - 4 = 1 / R := by rw [attained]; ring
  have hp : (5 / 2 : ℝ) * b ^ 2 + 4 * b = (-b) / R := by
    calc
      _ = (-b) * ((5 / 2 : ℝ) * (-b) - 4) := by ring
      _ = _ := by rw [hnorm, mul_one_div]
  have hcap : (-b) / R ≤ q := (div_le_iff₀ hR).2 (by
    simpa only [abs_of_neg hb0, mul_comm q R] using cap)
  have hqmax := (speed_bounds numerator kinetic speed).2
  linarith only [numerator, kinetic, hqmax, hcap, hp]

theorem cap_004 {b u q D R : ℝ}
    (numerator : q = 3 * u + 10 * b - b ^ 2 / 2)
    (kinetic : D = u + 6 * b + 3 * b ^ 2 / 2)
    (hu : 0 < u) (hq : 0 < q) (speed : q ≤ D) (regular : b < 2)
    (cap : |b| ≤ R * q) (hR : R ≤ 1 / 25) : b ≤ -(58 / 5 : ℝ) := by
  have h := (cap_amplitude_bound numerator kinetic hu hq speed regular
    (cap.trans (mul_le_mul_of_nonneg_right hR hq.le))).2
  norm_num at h ⊢
  exact h

theorem cap_010 {b u q D R : ℝ}
    (numerator : q = 3 * u + 10 * b - b ^ 2 / 2)
    (kinetic : D = u + 6 * b + 3 * b ^ 2 / 2)
    (hu : 0 < u) (hq : 0 < q) (speed : q ≤ D) (regular : b < 2)
    (cap : |b| ≤ R * q) (hR : R ≤ 1 / 10) : b ≤ -(28 / 5 : ℝ) := by
  have h := (cap_amplitude_bound numerator kinetic hu hq speed regular
    (cap.trans (mul_le_mul_of_nonneg_right hR hq.le))).2
  norm_num at h ⊢
  exact h

theorem cap_one_amplitude_impossible {b u q D : ℝ}
    (numerator : q = 3 * u + 10 * b - b ^ 2 / 2)
    (kinetic : D = u + 6 * b + 3 * b ^ 2 / 2)
    (hu : 0 < u) (hq : 0 < q) (speed : q ≤ D) (amp : |b| ≤ 1) : False := by
  have h := abs_le.mp amp
  rcases forbidden_interval numerator kinetic hu hq speed with hb | hb
  · linarith only [h.1, hb]
  · linarith only [h.2, hb]

end PositiveCanonical
