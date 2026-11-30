import CardPProof

namespace QControl

open Set

structure Background where
  E : ℝ → ℝ
  Ep : ℝ → ℝ
  externalDensity : ℝ → ℝ
  externalDensityDerivative : ℝ → ℝ
  externalPressure : ℝ → ℝ

/-- Pointwise premises of the matched Friedmann and conservation identity. -/
def MatchedAt (bg : Background) (a ΩDE X Xp w : ℝ) : Prop :=
  0 < bg.E a ∧
    2 * bg.E a * bg.Ep a = bg.externalDensityDerivative a + ΩDE * Xp ∧
    a * bg.externalDensityDerivative a = -3 * (bg.externalDensity a + bg.externalPressure a) ∧
    a * Xp = -3 * (1 + w) * X

noncomputable def soundF1 (bg : Background) (a b bp : ℝ) : ℝ :=
  CardPProof.q_BS_ext a (bg.E a) (bg.Ep a) 1 0 b bp
    (3 * (bg.externalDensity a + bg.externalPressure a) / (bg.E a) ^ 2)

theorem zero_sound_eq {bg : Background} {a ΩDE X Xp w : ℝ}
    (ha : 0 < a) (hm : MatchedAt bg a ΩDE X Xp w) :
    soundF1 bg a 0 0 = 3 * ΩDE * X * (1 + w) / (bg.E a) ^ 2 := by
  obtain ⟨hE, hF, hExt, hDE⟩ := hm
  have h := CardPProof.cardP_F1_external_cancellation ha.ne' hE.ne' hF hExt hDE
  simpa only [soundF1, CardPProof.q_BS_ext, sub_zero, zero_div, add_zero,
    mul_zero, zero_mul, div_one, mul_neg] using h

theorem zero_compatible_pointwise {bg : Background} {a ΩDE X Xp w R : ℝ}
    (ha : 0 < a) (hDE : 0 < ΩDE) (hX : 0 < X) (hw : 0 < 1 + w)
    (hR : 0 ≤ R) (hm : MatchedAt bg a ΩDE X Xp w) :
    let q := soundF1 bg a 0 0
    0 < q ∧ |(0 : ℝ)| ≤ R * q ∧ |(0 : ℝ)| ≤ 1 ∧ 0 < 2 - (0 : ℝ) := by
  have hE : 0 < bg.E a := hm.1
  have hq : 0 < soundF1 bg a 0 0 := by
    rw [zero_sound_eq ha hm]
    positivity
  exact ⟨hq, by rw [abs_zero]; exact mul_nonneg hR hq.le, by norm_num, by norm_num⟩

/-- One constant history for the entire family, with no monotonicity or
CPL assumption on the common equation of state. -/
theorem zero_compatible_on_band {family : Set Background}
    {ΩDE R : ℝ} {X Xp w : ℝ → ℝ}
    (hDE : 0 < ΩDE) (hR : 0 ≤ R)
    (hX : ∀ a ∈ Icc (1 / 3 : ℝ) 1, 0 < X a)
    (hw : ∀ a ∈ Icc (1 / 3 : ℝ) 1, 0 < 1 + w a)
    (hm : ∀ bg ∈ family, ∀ a ∈ Icc (1 / 3 : ℝ) 1, MatchedAt bg a ΩDE (X a) (Xp a) (w a)) :
    ∃ b : ℝ → ℝ,
      (∀ a, b a = 0) ∧ (∀ a, HasDerivAt b 0 a) ∧
      ∀ bg ∈ family, ∀ a ∈ Icc (1 / 3 : ℝ) 1,
        let q := soundF1 bg a (b a) 0
        0 < q ∧ |b a| ≤ R * q ∧ |b a| ≤ 1 ∧ 0 < 2 - b a := by
  refine ⟨fun _ => 0, fun _ => rfl, fun a => hasDerivAt_const a 0, ?_⟩
  intro bg hbg a ha
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num : 0 < (1 / 3 : ℝ)) ha.1
  exact zero_compatible_pointwise ha0 hDE (hX a ha) (hw a ha) hR (hm bg hbg a ha)

#print axioms zero_sound_eq
#print axioms zero_compatible_pointwise
#print axioms zero_compatible_on_band

end QControl
