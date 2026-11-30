import PositiveCanonical

namespace SignedSpeed

/-- Coefficient of the realized ratio `|b|/q` in `3D/q`. -/
noncomputable def coefficient (b : ℝ) : ℝ := if 0 ≤ b then 8 + 5 * b else -8 - 5 * b

theorem crossing_kinetic_relation {b u h q D : ℝ}
    (gradient : q = 10 * b + 3 * u - b ^ 2 / 2 - 2 * h) (crossing : h = 0)
    (kinetic : D = u + 6 * b + 3 * b ^ 2 / 2) : 3 * D = q + 8 * b + 5 * b ^ 2 := by
  have hq := PositiveCanonical.numerator_at_enthalpy_zero gradient crossing
  linarith only [hq, kinetic]

theorem normalized_kinetic {b q D r : ℝ} (hq : 0 < q)
    (kinetic : 3 * D = q + 8 * b + 5 * b ^ 2) (ratio : r = |b| / q) :
    3 * D = q * (1 + coefficient b * r) := by
  have hs : coefficient b * |b| = 8 * b + 5 * b ^ 2 := by
    unfold coefficient
    split_ifs with hb
    · rw [abs_of_nonneg hb]
      ring
    · rw [abs_of_neg (lt_of_not_ge hb)]
      ring
  have hRatioProd : q * r = |b| := by rw [ratio]; field_simp [hq.ne']
  calc
    3 * D = q + coefficient b * |b| := by rw [hs]; simpa only [add_assoc] using kinetic
    _ = q + coefficient b * (q * r) := by rw [hRatioProd]
    _ = _ := by ring

/-- In the negative part of the unit-amplitude class the speed exceeds three. -/
theorem negative_c1_speed {b q D r : ℝ} (hq : 0 < q) (hD : 0 < D)
    (kinetic : 3 * D = q + 8 * b + 5 * b ^ 2) (ratio : r = |b| / q)
    (hb : b < 0) (amplitude : |b| ≤ 1) : 3 < q / D := by
  have hr : 0 < r := by rw [ratio, abs_of_neg hb]; exact div_pos (neg_pos.mpr hb) hq
  have hc : coefficient b < 0 := by
    rw [coefficient, if_neg (not_le_of_gt hb)]
    linarith only [(abs_le.mp amplitude).1]
  have h : 1 + coefficient b * r < 1 := by linarith only [mul_neg_of_neg_of_pos hc hr]
  have hn := normalized_kinetic hq kinetic ratio
  rw [lt_div_iff₀ hD]
  linarith only [hn, mul_lt_mul_of_pos_left h hq]

theorem c1_speed_bound {b q D r : ℝ} (hq : 0 < q) (hD : 0 < D) (hb : b ≠ 0)
    (kinetic : 3 * D = q + 8 * b + 5 * b ^ 2) (ratio : r = |b| / q)
    (amplitude : |b| ≤ 1) (cap : r ≤ 1 / 25) :
    (75 / 38 : ℝ) ≤ q / D ∧ (q / D = 75 / 38 ↔ b = 1 ∧ r = 1 / 25) := by
  have hr : 0 < r := by rw [ratio]; exact div_pos (abs_pos.mpr hb) hq
  have hc : coefficient b ≤ 13 := by
    unfold coefficient
    split_ifs
    · linarith only [(abs_le.mp amplitude).2]
    · linarith only [(abs_le.mp amplitude).1]
  have hMiddle : coefficient b * r ≤ 13 * r := mul_le_mul_of_nonneg_right hc hr.le
  have hGain : coefficient b * r ≤ 13 / 25 := by linarith only [hMiddle, cap]
  have hn := normalized_kinetic hq kinetic ratio
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hD]
    linarith only [hn, mul_le_mul_of_nonneg_left hGain hq.le]
  · constructor
    · intro eqSpeed
      have eqQ := (div_eq_iff hD.ne').1 eqSpeed
      have eqGain : coefficient b * r = 13 / 25 := by
        apply mul_left_cancel₀ hq.ne'
        linarith only [eqQ, hn]
      have eqR : r = 1 / 25 := by linarith only [hMiddle, eqGain, cap]
      have eqC : coefficient b = 13 := by rw [eqR] at eqGain; linarith only [eqGain]
      refine ⟨?_, eqR⟩
      unfold coefficient at eqC
      split_ifs at eqC
      · linarith only [eqC]
      · linarith only [eqC, (abs_le.mp amplitude).1]
    · rintro ⟨hb1, hr1⟩
      rw [hb1, hr1] at hn
      norm_num [coefficient] at hn
      exact (div_eq_iff hD.ne').2 (by linarith only [hn])

theorem regular_open_interval_speed {b q D r : ℝ} (hq : 0 < q) (hD : 0 < D) (hb : b ≠ 0)
    (kinetic : 3 * D = q + 8 * b + 5 * b ^ 2) (ratio : r = |b| / q)
    (lower : -(26 / 5 : ℝ) < b) (upper : b < 2) (cap : r ≤ 1 / 25) :
    (75 / 43 : ℝ) < q / D := by
  have hr : 0 < r := by rw [ratio]; exact div_pos (abs_pos.mpr hb) hq
  have hc : coefficient b < 18 := by
    unfold coefficient
    split_ifs
    · linarith only [upper]
    · linarith only [lower]
  have hGain : coefficient b * r < 18 / 25 := by
    linarith only [mul_lt_mul_of_pos_right hc hr, cap]
  have hn := normalized_kinetic hq kinetic ratio
  rw [lt_div_iff₀ hD]
  linarith only [hn, mul_lt_mul_of_pos_left hGain hq]

/-- The full positive-canonical algebra at zero enthalpy with the specified cap.
This predicate is about a point, without a claim about a solution of the field equations. -/
def AlgebraicCrossing (b u q D r : ℝ) : Prop :=
  b ≠ 0 ∧ 0 < u ∧ 0 < q ∧ 0 < D ∧ q = 3 * u + 10 * b - b ^ 2 / 2 ∧
    D = u + 6 * b + 3 * b ^ 2 / 2 ∧ r = |b| / q ∧ r ≤ 1 / 25

theorem c1_edge_witness : AlgebraicCrossing 1 (31 / 6) 25 (38 / 3) (1 / 25) ∧
    |(1 : ℝ)| ≤ 1 ∧ (25 : ℝ) / (38 / 3) = 75 / 38 := by
  norm_num [AlgebraicCrossing]

theorem negative_edge_witness :
    AlgebraicCrossing (-(26 / 5)) (4888 / 75) 130 (1118 / 15) (1 / 25) ∧
    -(26 / 5 : ℝ) < 2 ∧ (130 : ℝ) / (1118 / 15) = 75 / 43 := by
  norm_num [AlgebraicCrossing]

end SignedSpeed
