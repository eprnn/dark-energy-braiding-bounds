import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace QPhase

/-- Known-phase and optional-phase masses, each split by reported status. -/
structure Masses where
  e : ℝ
  c : ℝ
  u : ℝ
  xe : ℝ
  xc : ℝ
  xu : ℝ
  he : 0 ≤ e
  hc : 0 ≤ c
  hu : 0 ≤ u
  hxe : 0 ≤ xe
  hxc : 0 ≤ xc
  hxu : 0 ≤ xu

def Masses.known (p : Masses) : ℝ := p.e + p.c + p.u

def Masses.lowerDenom (p : Masses) : ℝ := p.known + p.xc + p.xu

def Masses.upperDenom (p : Masses) : ℝ := p.known + p.xe + p.xu

def Masses.possible (p : Masses) : ℝ := p.known + p.xe + p.xc + p.xu

/-- Select phase members from each optional status. Resolve any amount of the
selected unresolved mass as genuinely excluded. Conditional fractions require
positive realized phase mass. -/
structure Completion (p : Masses) where
  ye : ℝ
  yc : ℝ
  yu : ℝ
  unresExcluded : ℝ
  hye0 : 0 ≤ ye
  hye : ye ≤ p.xe
  hyc0 : 0 ≤ yc
  hyc : yc ≤ p.xc
  hyu0 : 0 ≤ yu
  hyu : yu ≤ p.xu
  hUnres0 : 0 ≤ unresExcluded
  hUnres : unresExcluded ≤ p.u + yu
  hTotal : 0 < p.known + ye + yc + yu

def Completion.total {p : Masses} (s : Completion p) : ℝ :=
  p.known + s.ye + s.yc + s.yu

def Completion.excluded {p : Masses} (s : Completion p) : ℝ :=
  p.e + s.ye + s.unresExcluded

noncomputable def Completion.fraction {p : Masses} (s : Completion p) : ℝ :=
  s.excluded / s.total

theorem completion_nonempty_iff (p : Masses) : Nonempty (Completion p) ↔ 0 < p.possible := by
  constructor
  · rintro ⟨s⟩
    unfold Masses.possible
    linarith only [s.hTotal, s.hye, s.hyc, s.hyu]
  · intro h
    unfold Masses.possible at h
    exact ⟨⟨p.xe, p.xc, p.xu, 0, p.hxe, le_rfl, p.hxc, le_rfl, p.hxu, le_rfl,
      le_rfl, add_nonneg p.hu p.hxu, h⟩⟩

theorem denominators_positive {p : Masses} (h : 0 < p.known) :
    0 < p.lowerDenom ∧ 0 < p.upperDenom := by
  unfold Masses.lowerDenom Masses.upperDenom
  constructor
  · linarith only [h, p.hxc, p.hxu]
  · linarith only [h, p.hxe, p.hxu]

/-- Adding certified excluded mass cannot decrease the fraction of it.
Enlarging the denominator and shrinking the numerator then gives a lower bound. -/
private theorem fraction_lower {n D x trueNum trueDen : ℝ}
    (hn : 0 ≤ n) (hND : n ≤ D) (hD : 0 < D) (hx : 0 ≤ x)
    (hDen : 0 < trueDen) (hAddDen : trueDen ≤ D + x) (hAddNum : n + x ≤ trueNum) :
    n / D ≤ trueNum / trueDen := by
  have hDx : 0 < D + x := add_pos_of_pos_of_nonneg hD hx
  have hNx : 0 ≤ n + x := add_nonneg hn hx
  calc
    n / D ≤ (n + x) / (D + x) := by
      apply (div_le_div_iff₀ hD hDx).2
      nlinarith only [mul_nonneg (sub_nonneg.mpr hND) hx]
    _ ≤ (n + x) / trueDen :=
      (div_le_div_iff₀ hDx hDen).2 (mul_le_mul_of_nonneg_left hAddDen hNx)
    _ ≤ trueNum / trueDen := div_le_div_of_nonneg_right hAddNum hDen.le

theorem lower_bound {p : Masses} (s : Completion p) (hD : 0 < p.lowerDenom) :
    p.e / p.lowerDenom ≤ s.fraction := by
  have hND : p.e ≤ p.lowerDenom := by
    unfold Masses.lowerDenom Masses.known
    linarith only [p.hc, p.hu, p.hxc, p.hxu]
  have hAddDen : s.total ≤ p.lowerDenom + s.ye := by
    unfold Completion.total Masses.lowerDenom
    linarith only [s.hyc, s.hyu]
  have hAddNum : p.e + s.ye ≤ s.excluded := by
    unfold Completion.excluded
    linarith only [s.hUnres0]
  exact fraction_lower p.he hND hD s.hye0 s.hTotal hAddDen hAddNum

theorem upper_bound {p : Masses} (s : Completion p) (hD : 0 < p.upperDenom) :
    s.fraction ≤ (p.e + p.u + p.xe + p.xu) / p.upperDenom := by
  have hND : p.c ≤ p.upperDenom := by
    unfold Masses.upperDenom Masses.known
    linarith only [p.he, p.hu, p.hxe, p.hxu]
  have hAddDen : s.total ≤ p.upperDenom + s.yc := by
    unfold Completion.total Masses.upperDenom
    linarith only [s.hye, s.hyu]
  have hAddNum : p.c + s.yc ≤ s.total - s.excluded := by
    unfold Completion.total Completion.excluded Masses.known
    linarith only [s.hUnres]
  have h := fraction_lower p.hc hND hD s.hyc0 s.hTotal hAddDen hAddNum
  have htotal : 0 < s.total := s.hTotal
  change p.c / p.upperDenom ≤ (s.total - s.excluded) / s.total at h
  rw [sub_div, div_self htotal.ne'] at h
  have heq : (p.e + p.u + p.xe + p.xu) / p.upperDenom = 1 - p.c / p.upperDenom := by
    have hnum : p.e + p.u + p.xe + p.xu = p.upperDenom - p.c := by
      unfold Masses.upperDenom Masses.known
      ring
    rw [hnum, sub_div, div_self hD.ne']
  rw [heq]
  unfold Completion.fraction
  linarith only [h]

theorem conditional_bracket {p : Masses} (s : Completion p)
    (hl : 0 < p.lowerDenom) (hh : 0 < p.upperDenom) :
    p.e / p.lowerDenom ≤ s.fraction ∧
      s.fraction ≤ (p.e + p.u + p.xe + p.xu) / p.upperDenom :=
  ⟨lower_bound s hl, upper_bound s hh⟩

/-- A vanishing lower-corner denominator leaves only optional excluded mass. -/
theorem lower_denom_zero {p : Masses} (s : Completion p) (h : p.lowerDenom = 0) :
    s.fraction = 1 := by
  unfold Masses.lowerDenom Masses.known at h
  have hp : p.c + p.u + p.xc + p.xu = 0 := by
    linarith only [h, p.he, p.hc, p.hu, p.hxc, p.hxu]
  have heq : s.excluded = s.total := by
    unfold Completion.excluded Completion.total Masses.known
    linarith only [hp, p.hc, p.hu, p.hxc, p.hxu, s.hyc0, s.hyc, s.hyu0, s.hyu,
      s.hUnres0, s.hUnres]
  unfold Completion.fraction
  rw [heq, div_self (show 0 < s.total from s.hTotal).ne']

/-- A vanishing upper-corner denominator leaves only optional compatible mass. -/
theorem upper_denom_zero {p : Masses} (s : Completion p) (h : p.upperDenom = 0) :
    s.fraction = 0 := by
  unfold Masses.upperDenom Masses.known at h
  have heq : s.excluded = 0 := by
    unfold Completion.excluded
    linarith only [h, p.he, p.hc, p.hu, p.hxe, p.hxu,
      s.hye0, s.hye, s.hyu0, s.hyu, s.hUnres0, s.hUnres]
  simp [Completion.fraction, heq]

theorem lower_corner_attained {p : Masses} (h : 0 < p.lowerDenom) :
    ∃ s : Completion p, s.fraction = p.e / p.lowerDenom := by
  let s : Completion p :=
    ⟨0, p.xc, p.xu, 0, le_rfl, p.hxe, p.hxc, le_rfl, p.hxu, le_rfl, le_rfl,
      add_nonneg p.hu p.hxu, by simpa [Masses.lowerDenom] using h⟩
  exact ⟨s, by simp [s, Completion.fraction, Completion.excluded, Completion.total,
    Masses.lowerDenom]⟩

theorem upper_corner_attained {p : Masses} (h : 0 < p.upperDenom) :
    ∃ s : Completion p, s.fraction = (p.e + p.u + p.xe + p.xu) / p.upperDenom := by
  let s : Completion p :=
    ⟨p.xe, 0, p.xu, p.u + p.xu, p.hxe, le_rfl, le_rfl, p.hxc, p.hxu, le_rfl,
      add_nonneg p.hu p.hxu, le_rfl, by simpa [Masses.upperDenom] using h⟩
  refine ⟨s, ?_⟩
  change (p.e + p.xe + (p.u + p.xu)) / (p.known + p.xe + 0 + p.xu) =
    (p.e + p.u + p.xe + p.xu) / p.upperDenom
  simp only [Masses.upperDenom, add_zero]
  congr 1
  ring

#print axioms completion_nonempty_iff
#print axioms denominators_positive
#print axioms conditional_bracket
#print axioms lower_denom_zero
#print axioms upper_denom_zero
#print axioms lower_corner_attained
#print axioms upper_corner_attained

end QPhase
