import SignedSpeed
import Mathlib.Data.Real.Sqrt

namespace NonnegativeEnergy

/-- `pot` and `ext` are each divided by the positive quantity `M²H²`. -/
theorem friedmann_budget {b u pot ext : ℝ} (hp : 0 ≤ pot) (he : 0 ≤ ext)
    (friedmann : 3 = u / 2 + 3 * b + pot + ext) : u + 6 * b ≤ 6 := by
  linarith only [friedmann, hp, he]

theorem budget_saturation {b u pot ext : ℝ} (hp : 0 ≤ pot) (he : 0 ≤ ext)
    (friedmann : 3 = u / 2 + 3 * b + pot + ext) (sat : u + 6 * b = 6) :
    pot = 0 ∧ ext = 0 := by
  constructor <;> linarith only [friedmann, hp, he, sat]

private theorem signed_envelope {σ B q D u : ℝ} (hσ : σ ^ 2 = 1) (hB : 0 < B)
    (gradient : q = 3 * u + 10 * (σ * B) - (σ * B) ^ 2 / 2)
    (kinetic : D = u + 6 * (σ * B) + 3 * (σ * B) ^ 2 / 2)
    (budget : u + 6 * (σ * B) ≤ 6) (speed : q ≤ D) :
    q / B ≤ min (18 / B - 8 * σ - B / 2) ((5 / 2) * B + 4 * σ) := by
  have hBsq : (σ * B) ^ 2 = B ^ 2 := by rw [mul_pow, hσ, one_mul]
  have hsub := (PositiveCanonical.speed_bounds gradient kinetic speed).2
  have hF : q ≤ 18 - 8 * σ * B - B ^ 2 / 2 := by linarith only [gradient, budget, hBsq]
  apply le_min
  · rw [div_le_iff₀ hB]
    calc
      q ≤ 18 - 8 * σ * B - B ^ 2 / 2 := hF
      _ = (18 / B - 8 * σ - B / 2) * B := by field_simp [hB.ne']
  · rw [div_le_iff₀ hB]
    linarith only [hsub, hBsq]

private theorem signed_amplitude_floor {σ B q D u : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hB : 0 < B) (hq : 0 < q)
    (gradient : q = 3 * u + 10 * (σ * B) - (σ * B) ^ 2 / 2)
    (kinetic : D = u + 6 * (σ * B) + 3 * (σ * B) ^ 2 / 2)
    (budget : u + 6 * (σ * B) ≤ 6) (speed : q ≤ D) :
    2 / (5 * Real.sqrt 10 - 2 * σ) ≤ B / q := by
  let edge : ℝ := Real.sqrt 10 - 2 * σ
  let rate : ℝ := (5 / 2) * edge + 4 * σ
  have hσsq : σ ^ 2 = 1 := by rcases hσ with h | h <;> norm_num [h]
  have hσle : σ ≤ 1 := by rcases hσ with h | h <;> norm_num [h]
  have hSqrt : (3 : ℝ) < Real.sqrt 10 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hSqrtSq : Real.sqrt (10 : ℝ) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hEdge : 0 < edge := by dsimp [edge]; linarith only [hSqrt, hσle]
  have hRateEq : rate = (5 * Real.sqrt 10 - 2 * σ) / 2 := by dsimp [rate, edge]; ring
  have hDen : 0 < 5 * Real.sqrt 10 - 2 * σ := by linarith only [hSqrt, hσle]
  have hRate : 0 < rate := by linarith only [hDen, hRateEq]
  have hEnvelopes := signed_envelope hσsq hB gradient kinetic budget speed
  have hEdgeEq : 18 / edge - 8 * σ - edge / 2 = rate := by
    have h : 18 = (rate + 8 * σ + edge / 2) * edge := by
      dsimp [rate, edge]
      nlinarith only [hSqrtSq, hσsq]
    have hh := (div_eq_iff hEdge.ne').2 h
    linarith only [hh]
  have hUpper : q / B ≤ rate := by
    by_cases hBe : B ≤ edge
    · have hL := hEnvelopes.trans (min_le_right _ _)
      dsimp [rate]
      linarith only [hL, hBe]
    · have hBe' : edge ≤ B := le_of_lt (lt_of_not_ge hBe)
      have hInv : (18 : ℝ) / B ≤ 18 / edge :=
        div_le_div_of_nonneg_left (by norm_num) hEdge hBe'
      have hL := hEnvelopes.trans (min_le_left _ _)
      linarith only [hL, hInv, hEdgeEq, hBe']
  have hProduct : q ≤ B * rate := by
    have h := (div_le_iff₀ hB).1 hUpper
    linarith only [h]
  have hFrac : 1 / rate ≤ B / q := by
    rw [div_le_div_iff₀ hRate hq, one_mul]
    exact hProduct
  have hGoal : 1 / rate = 2 / (5 * Real.sqrt 10 - 2 * σ) := by
    rw [hRateEq]
    field_simp [hDen.ne']
  rw [← hGoal]
  exact hFrac

theorem subluminal_ratio_by_sign {b q D u : ℝ}
    (gradient : q = 3 * u + 10 * b - b ^ 2 / 2)
    (kinetic : D = u + 6 * b + 3 * b ^ 2 / 2)
    (hq : 0 < q) (speed : q ≤ D) (budget : u + 6 * b ≤ 6) :
    b ≠ 0 ∧ (0 < b → 2 / (5 * Real.sqrt 10 - 2) ≤ |b| / q) ∧
      (b < 0 → 2 / (5 * Real.sqrt 10 + 2) ≤ |b| / q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hb
    rw [hb] at gradient kinetic
    linarith only [gradient, kinetic, hq, speed]
  · intro hb
    have h := signed_amplitude_floor (σ := 1) (Or.inl rfl) hb hq
      (by simpa only [one_mul] using gradient) (by simpa only [one_mul] using kinetic)
      (by simpa only [one_mul] using budget) speed
    simpa [abs_of_pos hb] using h
  · intro hb
    have h := signed_amplitude_floor (σ := -1) (Or.inr rfl) (neg_pos.mpr hb) hq
      (by simpa only [neg_one_mul, neg_neg] using gradient) (by simpa only [neg_one_mul, neg_neg] using kinetic)
      (by simpa only [neg_one_mul, neg_neg] using budget) speed
    simpa [abs_of_neg hb, sub_neg_eq_add] using h

theorem subluminal_ratio_floor {b q D u : ℝ}
    (gradient : q = 3 * u + 10 * b - b ^ 2 / 2)
    (kinetic : D = u + 6 * b + 3 * b ^ 2 / 2)
    (hq : 0 < q) (speed : q ≤ D) (budget : u + 6 * b ≤ 6) :
    2 / (5 * Real.sqrt 10 + 2) ≤ |b| / q := by
  obtain ⟨hNonzero, hPositive, hNegative⟩ := subluminal_ratio_by_sign gradient kinetic hq speed budget
  rcases lt_or_gt_of_ne hNonzero with hb | hb
  · exact hNegative hb
  · have hs : (3 : ℝ) < Real.sqrt 10 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hd : 0 < 5 * Real.sqrt 10 - 2 := by linarith only [hs]
    have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hd
      (by linarith : 5 * Real.sqrt 10 - 2 ≤ 5 * Real.sqrt 10 + 2)
    exact h.trans (hPositive hb)

theorem one_ninth_lt_friedmann_floor : (1 / 9 : ℝ) < 2 / (5 * Real.sqrt 10 + 2) := by
  have hs : Real.sqrt (10 : ℝ) < 16 / 5 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hd : 0 < 5 * Real.sqrt 10 + 2 := by positivity
  rw [lt_div_iff₀ hd]
  linarith only [hs]

/-- At a low-ratio subluminal point the regular branch requires negative
braiding and a negative combined potential and external density. -/
theorem low_ratio_requires_negative_total {b q D u pot ext : ℝ}
    (gradient : q = 3 * u + 10 * b - b ^ 2 / 2)
    (kinetic : D = u + 6 * b + 3 * b ^ 2 / 2)
    (friedmann : 3 = u / 2 + 3 * b + pot + ext)
    (hq : 0 < q) (speed : q ≤ D) (regular : b < 2) (ratio : |b| / q < 1 / 9) :
    b < -(26 / 5 : ℝ) ∧ pot + ext < 0 := by
  have hqMin : 9 * |b| < q := by linarith only [(div_lt_iff₀ hq).1 ratio]
  have hqMax := (PositiveCanonical.speed_bounds gradient kinetic speed).2
  have hb : b < 0 := by
    by_contra! h
    rw [abs_of_nonneg h] at hqMin
    have hc : (5 / 2 : ℝ) * b - 5 ≤ 0 := by linarith only [regular]
    linarith only [hqMin, hqMax, mul_nonpos_of_nonneg_of_nonpos h hc]
  have hNegBig : b < -(26 / 5 : ℝ) := by
    by_contra! h
    rw [abs_of_neg hb] at hqMin
    have hc : (5 / 2 : ℝ) * (-b) - 13 ≤ 0 := by linarith only [h]
    linarith only [hqMin, hqMax, mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hb.le) hc]
  refine ⟨hNegBig, ?_⟩
  by_contra! hTotals
  have bound : u + 6 * b ≤ 6 := by linarith only [friedmann, hTotals]
  have hFloor := subluminal_ratio_floor gradient kinetic hq speed bound
  exact (not_lt_of_ge hFloor) (ratio.trans one_ninth_lt_friedmann_floor)

theorem subluminal_edge_witness :
    let b : ℝ := -(2 + Real.sqrt 10)
    let u : ℝ := 18 + 6 * Real.sqrt 10
    let q : ℝ := 27 + 6 * Real.sqrt 10
    let D := q
    b < 0 ∧ 0 < u ∧ 0 < q ∧ 0 < D ∧ q ≤ D ∧ u + 6 * b = 6 ∧
      q = 3 * u + 10 * b - b ^ 2 / 2 ∧ D = u + 6 * b + 3 * b ^ 2 / 2 ∧
      |b| / q = 2 / (2 + 5 * Real.sqrt 10) := by
  have hSqrtSq : Real.sqrt (10 : ℝ) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hb : -(2 + Real.sqrt (10 : ℝ)) < 0 := neg_lt_zero.mpr (by positivity)
  dsimp only
  refine ⟨hb, by positivity, by positivity, by positivity, le_rfl, by ring, ?_, ?_, ?_⟩
  · nlinarith only [hSqrtSq]
  · nlinarith only [hSqrtSq]
  · rw [abs_of_neg hb]
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    nlinarith only [hSqrtSq]

theorem subluminal_positive_edge_witness :
    let b : ℝ := Real.sqrt 10 - 2
    let u : ℝ := 18 - 6 * Real.sqrt 10
    let q : ℝ := 27 - 6 * Real.sqrt 10
    let D := q
    0 < b ∧ u < 0 ∧ 0 < q ∧ 0 < D ∧ q ≤ D ∧ u + 6 * b = 6 ∧
      q = 3 * u + 10 * b - b ^ 2 / 2 ∧ D = u + 6 * b + 3 * b ^ 2 / 2 ∧
      |b| / q = 2 / (5 * Real.sqrt 10 - 2) := by
  have hSqrtSq : Real.sqrt (10 : ℝ) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hl : (3 : ℝ) < Real.sqrt 10 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hh : Real.sqrt (10 : ℝ) < 16 / 5 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hb : 0 < Real.sqrt (10 : ℝ) - 2 := by linarith only [hl]
  have hu : 18 - 6 * Real.sqrt (10 : ℝ) < 0 := by linarith only [hl]
  have hq : 0 < 27 - 6 * Real.sqrt (10 : ℝ) := by linarith only [hh]
  have hd : 0 < 5 * Real.sqrt (10 : ℝ) - 2 := by linarith only [hl]
  dsimp only
  refine ⟨hb, hu, hq, hq, le_rfl, by ring, ?_, ?_, ?_⟩
  · nlinarith only [hSqrtSq]
  · nlinarith only [hSqrtSq]
  · rw [abs_of_pos hb]
    apply (div_eq_div_iff hq.ne' hd.ne').2
    nlinarith only [hSqrtSq]

theorem capped_signed_amplitude {b q u : ℝ} (hq : 0 < q)
    (gradient : q = 3 * u + 10 * b - b ^ 2 / 2) (budget : u + 6 * b ≤ 6)
    (cap : |b| / q ≤ 1 / 25) : -(5 * Real.sqrt 13 - 17) ≤ b ∧ b ≤ 15 * Real.sqrt 5 - 33 := by
  have hqMin : 25 * |b| ≤ q := by linarith only [(div_le_iff₀ hq).1 cap]
  have hqMax : q ≤ 18 - 8 * b - b ^ 2 / 2 := by linarith only [gradient, budget]
  have hs5 : Real.sqrt (5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs13 : Real.sqrt (13 : ℝ) ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hPositive : 0 ≤ 15 * Real.sqrt 5 - 33 := by
    have h : (11 / 5 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith only [h]
  have hNegative : -(5 * Real.sqrt 13 - 17) ≤ 0 := by
    have h : (17 / 5 : ℝ) < Real.sqrt 13 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith only [h]
  by_cases hb : 0 ≤ b
  · rw [abs_of_nonneg hb] at hqMin
    have hSquare : (b + 33) ^ 2 ≤ (15 * Real.sqrt 5) ^ 2 := by
      nlinarith only [hqMin, hqMax, hs5]
    have hRoot := (sq_le_sq₀ (by positivity : 0 ≤ b + 33) (by positivity : 0 ≤ 15 * Real.sqrt 5)).1 hSquare
    exact ⟨hNegative.trans hb, by linarith only [hRoot]⟩
  · have hb' := lt_of_not_ge hb
    rw [abs_of_neg hb'] at hqMin
    have hSquare : (-b + 17) ^ 2 ≤ (5 * Real.sqrt 13) ^ 2 := by
      nlinarith only [hqMin, hqMax, hs13]
    have hRoot := (sq_le_sq₀ (by linarith only [hb'] : 0 ≤ -b + 17) (by positivity : 0 ≤ 5 * Real.sqrt 13)).1 hSquare
    exact ⟨by linarith only [hRoot], hb'.le.trans hPositive⟩

theorem capped_sound_speed {b q u D : ℝ} (hq : 0 < q) (hD : 0 < D)
    (gradient : q = 3 * u + 10 * b - b ^ 2 / 2) (kinetic : D = u + 6 * b + 3 * b ^ 2 / 2)
    (budget : u + 6 * b ≤ 6) (cap : |b| / q ≤ 1 / 25) : 2 < q / D ∧ (b < 0 → 3 < q / D) := by
  obtain ⟨hLower, hUpper⟩ := capped_signed_amplitude hq gradient budget cap
  let r := |b| / q
  have hr : 0 ≤ r := div_nonneg (abs_nonneg b) hq.le
  have hn : 3 * D = q * (1 + SignedSpeed.coefficient b * r) :=
    SignedSpeed.normalized_kinetic hq (by linarith only [kinetic, gradient]) rfl
  have hNeg : b < 0 → 3 < q / D := by
    intro hb
    have hs : Real.sqrt (13 : ℝ) < 93 / 25 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
    have hc : SignedSpeed.coefficient b < 0 := by
      rw [SignedSpeed.coefficient, if_neg (not_le_of_gt hb)]
      linarith only [hs, hLower]
    have hr' : 0 < r := by dsimp [r]; exact div_pos (abs_pos.mpr hb.ne) hq
    have hh : 1 + SignedSpeed.coefficient b * r < 1 := by linarith only [mul_neg_of_neg_of_pos hc hr']
    rw [lt_div_iff₀ hD]
    linarith only [hn, mul_lt_mul_of_pos_left hh hq]
  refine ⟨?_, hNeg⟩
  by_cases hb : b < 0
  · exact (by norm_num : (2 : ℝ) < 3).trans (hNeg hb)
  · have hb' : 0 ≤ b := le_of_not_gt hb
    have hs : Real.sqrt (5 : ℝ) < 56 / 25 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
    have hc : SignedSpeed.coefficient b ≤ 11 := by
      rw [SignedSpeed.coefficient, if_pos hb']
      linarith only [hs, hUpper]
    have hCap : r ≤ 1 / 25 := cap
    have hh : 1 + SignedSpeed.coefficient b * r ≤ 36 / 25 := by
      linarith only [mul_le_mul_of_nonneg_right hc hr, hCap]
    rw [lt_div_iff₀ hD]
    linarith only [hn, hq, mul_le_mul_of_nonneg_left hh hq.le]

end NonnegativeEnergy
