import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Phantom-Crossing Sound-Speed and Energy-Condition Bounds (`LocalSpeedBounds.lean`)

Formalized in Lean 4.24.0 (`--trust=0 -DwarningAsError=true`, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`).

Algebraic consequences at a rolling phantom-crossing epoch (`h = 0`, `q > 0`, `D > 0`) for a
linear kinetic term `K(X) = α X - V(φ)` (of **either** kinetic sign `α ∈ ℝ`) with constant cubic
braiding coupling `G_{3,X} = const`:
- `D = u + 6 b + (3/2) b^2` (dimensionless kinetic-matrix coefficient),
- `q = 3 u + 10 b - (1/2) b^2` (dimensionless gradient-stability coefficient),
- `c_s^2 = q / D`, and `r = |b| / q` (local braiding-to-gradient ratio; `s = 1 / r` when `b ≠ 0`).

Scope note: every theorem below is a purely local algebraic statement at a single crossing tuple
`(u, b)` with `q > 0`, `D > 0` (and where stated, subluminality `q ≤ D` and/or flat Friedmann
nonnegative potential + external density `u/2 + 3 b ≤ 3`). No global cosmological trajectory claim
is implied.
-/

namespace LocalSpeedBounds

/-- 1. Exact local speed identity (holds for either kinetic sign `u ∈ ℝ` and any potential `V`):
    `3 D = q + (8 + 5 b) b`. -/
theorem local_speed_identity (u b : ℝ) :
    let D : ℝ := u + 6 * b + (3 / 2 : ℝ) * b ^ 2
    let q : ℝ := 3 * u + 10 * b - (1 / 2 : ℝ) * b ^ 2
    3 * D = q + (8 + 5 * b) * b := by
  dsimp only
  ring

/-- 2. Unconditional subluminal floor on the positive-braiding branch (`b > 0`, either kinetic sign,
    any potential): `b / q ≥ 2 / (8 + 5 b)`, and on the regular branch `0 < b < 2`, `b / q > 1 / 9`. -/
theorem local_subluminal_pos_b_bound
    {u b : ℝ}
    (hb0 : 0 < b)
    (hq : 0 < 3 * u + 10 * b - (1 / 2 : ℝ) * b ^ 2)
    (hsub : 3 * u + 10 * b - (1 / 2 : ℝ) * b ^ 2 ≤ u + 6 * b + (3 / 2 : ℝ) * b ^ 2) :
    let q : ℝ := 3 * u + 10 * b - (1 / 2 : ℝ) * b ^ 2
    2 / (8 + 5 * b) ≤ b / q ∧ (b < 2 → (1 / 9 : ℝ) < b / q) := by
  dsimp only
  set q : ℝ := 3 * u + 10 * b - (1 / 2 : ℝ) * b ^ 2
  set D : ℝ := u + 6 * b + (3 / 2 : ℝ) * b ^ 2
  have hid : 3 * D = q + (8 + 5 * b) * b := local_speed_identity u b
  have h2q : 2 * q ≤ (8 + 5 * b) * b := by linarith
  have hden : 0 < 8 + 5 * b := by linarith
  have hmain : 2 / (8 + 5 * b) ≤ b / q := by
    rw [div_le_div_iff₀ hden hq]
    linarith
  refine ⟨hmain, fun hb2 => ?_⟩
  have hstrict : (1 / 9 : ℝ) < 2 / (8 + 5 * b) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 9) hden]
    linarith
  linarith

/-- 3. Unconditional subluminal small-ratio fork on the regular branch `b < 2` (either kinetic sign,
    any potential): if `q > 0`, `c_s^2 ≤ 1` (`q ≤ D`), and `|b| / q < 1 / 9`, then `b < -26 / 5`. -/
theorem local_subluminal_small_r_fork
    {u b : ℝ}
    (hb2 : b < 2)
    (hq : 0 < 3 * u + 10 * b - (1 / 2 : ℝ) * b ^ 2)
    (hsub : 3 * u + 10 * b - (1 / 2 : ℝ) * b ^ 2 ≤ u + 6 * b + (3 / 2 : ℝ) * b ^ 2)
    (hr : |b| / (3 * u + 10 * b - (1 / 2 : ℝ) * b ^ 2) < 1 / 9) :
    b < -(26 / 5 : ℝ) := by
  set q : ℝ := 3 * u + 10 * b - (1 / 2 : ℝ) * b ^ 2
  set D : ℝ := u + 6 * b + (3 / 2 : ℝ) * b ^ 2
  have hid : 3 * D = q + (8 + 5 * b) * b := local_speed_identity u b
  have h2q : 2 * q ≤ (8 + 5 * b) * b := by linarith
  have h9b : 9 * |b| < q := by
    rw [div_lt_div_iff₀ hq (by norm_num : (0 : ℝ) < 9)] at hr
    linarith
  have hneg : b < 0 := by
    by_contra hge
    push_neg at hge
    have hlt : 18 * b < 2 * q := by
      have : |b| = b := abs_of_nonneg hge
      linarith
    have hquad : (8 + 5 * b) * b ≤ 18 * b := by
      nlinarith
    linarith
  have habs : |b| = -b := abs_of_neg hneg
  have h1 : 18 * (-b) < (8 + 5 * b) * b := by linarith
  nlinarith

/-- 4. Amplitude-capped sound-speed floor (`|b| ≤ 1`, `r = |b|/q ≤ 1/25`, either kinetic sign,
    any potential): `c_s^2 = q / D ≥ 75 / 38`. -/
theorem local_amplitude_cap_cs2_floor
    {u b : ℝ}
    (hb1 : |b| ≤ 1)
    (hq : 0 < 3 * u + 10 * b - (1 / 2 : ℝ) * b ^ 2)
    (hD : 0 < u + 6 * b + (3 / 2 : ℝ) * b ^ 2)
    (hr : |b| / (3 * u + 10 * b - (1 / 2 : ℝ) * b ^ 2) ≤ 1 / 25) :
    (75 / 38 : ℝ) ≤ (3 * u + 10 * b - (1 / 2 : ℝ) * b ^ 2) / (u + 6 * b + (3 / 2 : ℝ) * b ^ 2) := by
  set q : ℝ := 3 * u + 10 * b - (1 / 2 : ℝ) * b ^ 2
  set D : ℝ := u + 6 * b + (3 / 2 : ℝ) * b ^ 2
  have hid : 3 * D = q + (8 + 5 * b) * b := local_speed_identity u b
  have h25b : 25 * |b| ≤ q := by
    rw [div_le_div_iff₀ hq (by norm_num : (0 : ℝ) < 25)] at hr
    linarith
  have hbounds := abs_le.mp hb1
  have hterm : (8 + 5 * b) * b ≤ 13 * |b| := by
    by_cases h0 : 0 ≤ b
    · rw [abs_of_nonneg h0]
      nlinarith
    · push_neg at h0
      rw [abs_of_neg h0]
      nlinarith
  have h3D : 3 * D ≤ (38 / 25 : ℝ) * q := by linarith
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 38) hD]
  linarith

/-- 5. Conditional nonnegative-potential (`V ≥ 0`, `ρ_ext ≥ 0` ⇒ flat Friedmann `u/2 + 3 b ≤ 3`)
    subluminal floor on `b > 0` (either kinetic sign): `b / q ≥ 2 / (5 √10 - 2)`. -/
theorem local_nonneg_potential_pos_b_floor
    {u b : ℝ}
    (hb0 : 0 < b)
    (hq : 0 < 3 * u + 10 * b - (1 / 2 : ℝ) * b ^ 2)
    (hsub : 3 * u + 10 * b - (1 / 2 : ℝ) * b ^ 2 ≤ u + 6 * b + (3 / 2 : ℝ) * b ^ 2)
    (hF : u / 2 + 3 * b ≤ 3) :
    2 / (5 * Real.sqrt 10 - 2) ≤ b / (3 * u + 10 * b - (1 / 2 : ℝ) * b ^ 2) := by
  set q : ℝ := 3 * u + 10 * b - (1 / 2 : ℝ) * b ^ 2
  set D : ℝ := u + 6 * b + (3 / 2 : ℝ) * b ^ 2
  set s : ℝ := Real.sqrt 10
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : s ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hs_gt3 : 3 < s := by
    have : (3 : ℝ) ^ 2 < s ^ 2 := by linarith
    nlinarith
  have hden : 0 < 5 * s - 2 := by linarith
  have hid : 3 * D = q + (8 + 5 * b) * b := local_speed_identity u b
  have h2q : 2 * q ≤ (8 + 5 * b) * b := by linarith
  have hFq : q ≤ 18 - 8 * b - (1 / 2 : ℝ) * b ^ 2 := by
    have hu : u ≤ 6 - 6 * b := by linarith
    change 3 * u + 10 * b - (1 / 2 : ℝ) * b ^ 2 ≤ 18 - 8 * b - (1 / 2 : ℝ) * b ^ 2
    linarith
  -- Goal: `2 / (5 s - 2) ≤ b / q`, equivalent to `2 q ≤ (5 s - 2) b`.
  rw [div_le_div_iff₀ hden hq]
  by_cases hcase : b ≤ s - 2
  · nlinarith
  · push_neg at hcase
    -- For `b > s - 2`, Friedmann gives `2 q ≤ 36 - 16 b - b^2 ≤ (5 s - 2) b`
    -- because `(b - (s - 2)) * (b + (6 * s - 12))` ... use exact algebraic factorization:
    -- `(5 s - 2) b - (36 - 16 b - b^2) = b^2 + (5 s + 14) b - 36`.
    -- At `b = s - 2`: `(s-2)^2 + (5s+14)(s-2) - 36 = (10 - 4s + 4) + (50 + 4s - 28) - 36 = 0`!
    have hpoly : 0 < b ^ 2 + (5 * s + 14) * b - 36 := by
      have h0 : (s - 2) ^ 2 + (5 * s + 14) * (s - 2) - 36 = 0 := by
        nlinarith [hs2]
      have hdiff : b ^ 2 + (5 * s + 14) * b - 36
          = (b - (s - 2)) * (b + (s - 2) + (5 * s + 14)) := by
        nlinarith [h0]
      rw [hdiff]
      have h1 : 0 < b - (s - 2) := by linarith
      have h2 : 0 < b + (s - 2) + (5 * s + 14) := by linarith
      exact mul_pos h1 h2
    linarith

/-- 6. Unified conditional nonnegative-potential (`V ≥ 0`, `ρ_ext ≥ 0` ⇒ `u/2 + 3 b ≤ 3`)
    subluminal floor across **BOTH** kinetic signs and all regular `b < 2`:
    `|b| / q ≥ 2 / (2 + 5 √10) > 1 / 9`. -/
theorem local_nonneg_potential_unified_floor
    {u b : ℝ}
    (hq : 0 < 3 * u + 10 * b - (1 / 2 : ℝ) * b ^ 2)
    (hsub : 3 * u + 10 * b - (1 / 2 : ℝ) * b ^ 2 ≤ u + 6 * b + (3 / 2 : ℝ) * b ^ 2)
    (hF : u / 2 + 3 * b ≤ 3) :
    let q : ℝ := 3 * u + 10 * b - (1 / 2 : ℝ) * b ^ 2
    2 / (2 + 5 * Real.sqrt 10) ≤ |b| / q ∧ (1 / 9 : ℝ) < 2 / (2 + 5 * Real.sqrt 10) := by
  dsimp only
  set q : ℝ := 3 * u + 10 * b - (1 / 2 : ℝ) * b ^ 2
  set D : ℝ := u + 6 * b + (3 / 2 : ℝ) * b ^ 2
  set s : ℝ := Real.sqrt 10
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : s ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hs_gt3 : 3 < s := by nlinarith
  have hs_lt32 : s < (16 / 5 : ℝ) := by
    have : s ^ 2 < (16 / 5 : ℝ) ^ 2 := by norm_num [hs2]
    nlinarith
  have hden : 0 < 2 + 5 * s := by linarith
  have hgt_ninth : (1 / 9 : ℝ) < 2 / (2 + 5 * s) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 9) hden]
    linarith
  refine ⟨?_, hgt_ninth⟩
  rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
  · -- Case `b < 0`: write `B = -b > 0`.
    set B : ℝ := -b
    have hB : 0 < B := by linarith
    have habs : |b| = B := abs_of_neg hb_neg
    rw [habs, div_le_div_iff₀ hden hq]
    have hid : 3 * D = q + (8 + 5 * b) * b := local_speed_identity u b
    have h2q : 2 * q ≤ B * (5 * B - 8) := by nlinarith
    have hFq : 2 * q ≤ 36 + 16 * B - B ^ 2 := by
      have hu : u ≤ 6 + 6 * B := by linarith
      have hqdef : q = 3 * u + 10 * b - (1 / 2 : ℝ) * b ^ 2 := rfl
      have hBdef : B = -b := rfl
      nlinarith
    by_cases hcase : B ≤ 2 + s
    · -- `2 q ≤ B (5 B - 8) ≤ B (5 (2 + s) - 8) = B (2 + 5 s)`.
      nlinarith
    · push_neg at hcase
      -- For `B > 2 + s`, `2 q ≤ 36 + 16 B - B^2 < (2 + 5 s) B`
      -- because `B^2 + (5 s - 14) B - 36 = (B - (2 + s)) * (B + (6 s - 12)) > 0`.
      have hpoly : 0 < B ^ 2 + (5 * s - 14) * B - 36 := by
        have h0 : (2 + s) ^ 2 + (5 * s - 14) * (2 + s) - 36 = 0 := by
          nlinarith [hs2]
        have hdiff : B ^ 2 + (5 * s - 14) * B - 36
            = (B - (2 + s)) * (B + (2 + s) + (5 * s - 14)) := by
          nlinarith [h0]
        rw [hdiff]
        have h1 : 0 < B - (2 + s) := by linarith
        have h2 : 0 < B + (2 + s) + (5 * s - 14) := by linarith
        exact mul_pos h1 h2
      linarith
  · -- Case `b = 0`: `q = 3 u > 0` and `D = u`, contradicting `q ≤ D`.
    exfalso
    linarith
  · -- Case `b > 0`: follows from the strictly sharper `2 / (5 s - 2) ≤ b / q`.
    have hpos := local_nonneg_potential_pos_b_floor hb_pos hq hsub hF
    have habs : |b| = b := abs_of_nonneg hb_pos.le
    rw [habs]
    have hcmp : 2 / (2 + 5 * s) ≤ 2 / (5 * s - 2) := by
      rw [div_le_div_iff₀ hden (by linarith)]
      linarith
    linarith

end LocalSpeedBounds

#print axioms LocalSpeedBounds.local_speed_identity
#print axioms LocalSpeedBounds.local_subluminal_pos_b_bound
#print axioms LocalSpeedBounds.local_subluminal_small_r_fork
#print axioms LocalSpeedBounds.local_amplitude_cap_cs2_floor
#print axioms LocalSpeedBounds.local_nonneg_potential_pos_b_floor
#print axioms LocalSpeedBounds.local_nonneg_potential_unified_floor
