import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace LocalEnthalpy

open Filter Topology

/-- Pointwise identities supplied by the matched constant-cubic model. -/
theorem polynomial_identity {b u h J bN ε q : ℝ}
    (hh : h = u + 3 * b - J)
    (hbN : bN = 3 * J - ε * b)
    (hq : q = bN + (1 + ε) * b - b ^ 2 / 2 + h) :
    q = 10 * b + 3 * u - b ^ 2 / 2 - 2 * h := by
  rw [hq, hbN]
  linarith only [hh]

/-- A stable point at nonnegative scalar enthalpy must have positive braiding. -/
theorem braiding_pos {b u h q : ℝ}
    (identity : q = 10 * b + 3 * u - b ^ 2 / 2 - 2 * h)
    (hu : u ≤ 0) (hh : 0 ≤ h) (hq : 0 < q) : 0 < b := by
  by_contra! hb
  linarith only [identity, hu, hh, hq, hb, sq_nonneg b]

theorem zero_braiding_unstable {u h q : ℝ}
    (identity : q = 10 * 0 + 3 * u - (0 : ℝ) ^ 2 / 2 - 2 * h)
    (hu : u ≤ 0) (hh : 0 ≤ h) : q ≤ 0 := by
  norm_num at identity
  linarith only [identity, hu, hh]

theorem strict_ratio {b u h q : ℝ}
    (identity : q = 10 * b + 3 * u - b ^ 2 / 2 - 2 * h)
    (hu : u ≤ 0) (hh : 0 ≤ h) (hq : 0 < q) : 1 / 10 < |b| / q := by
  have hb := braiding_pos identity hu hh hq
  rw [abs_of_pos hb, lt_div_iff₀ hq]
  have hsq : 0 < b ^ 2 := by positivity
  linarith only [identity, hu, hh, hsq]

theorem necessary_enthalpy {b u h q R : ℝ}
    (identity : q = 10 * b + 3 * u - b ^ 2 / 2 - 2 * h)
    (cap : |b| ≤ R * q) :
    2 * h ≤ (10 * R - 1) * q - b ^ 2 / 2 + 3 * u := by
  have hb := (le_abs_self b).trans cap
  rw [sub_mul, one_mul]
  linarith only [identity, hb]

theorem small_cap_forces_phantom {b u h q R : ℝ}
    (identity : q = 10 * b + 3 * u - b ^ 2 / 2 - 2 * h)
    (hu : u ≤ 0) (hq : 0 < q) (hR : R ≤ 1 / 10) (cap : |b| ≤ R * q) : h < 0 := by
  by_contra! hh
  have hr := (lt_div_iff₀ hq).1 (strict_ratio identity hu hh hq)
  exact (not_le_of_gt hr) (cap.trans (mul_le_mul_of_nonneg_right hR hq.le))

theorem strict_cap_margin {b u h q R : ℝ}
    (identity : q = 10 * b + 3 * u - b ^ 2 / 2 - 2 * h)
    (hu : u ≤ 0) (hq : 0 < q) (hR : R < 1 / 10) (cap : |b| ≤ R * q) :
    h ≤ -(1 - 10 * R) * q / 2 ∧ -(1 - 10 * R) * q / 2 < 0 := by
  have hh := necessary_enthalpy identity cap
  constructor
  · rw [sub_mul, one_mul] at hh
    rw [neg_mul, sub_mul, one_mul]
    linarith only [hh, hu, sq_nonneg b]
  · apply div_neg_of_neg_of_pos _ (by norm_num)
    exact mul_neg_of_neg_of_pos (by linarith only [hR]) hq

/-! The source formulas are inputs. Their normalization and clock changes are exact. -/

noncomputable def X (v : ℝ) : ℝ := v ^ 2 / 2
noncomputable def bValue (γ M H v : ℝ) : ℝ := γ * v ^ 3 / (M ^ 2 * H)
noncomputable def JValue (γ M H v vdot : ℝ) : ℝ := γ * v ^ 2 * vdot / (M ^ 2 * H ^ 2)
noncomputable def epsilon (H Hdot : ℝ) : ℝ := Hdot / H ^ 2
noncomputable def uValue (M H v KX : ℝ) : ℝ := 2 * X v * KX / (M ^ 2 * H ^ 2)
noncomputable def enthalpy (M H ρ p : ℝ) : ℝ := (ρ + p) / (M ^ 2 * H ^ 2)

/-- Homogeneous density specialized from the prescribed constant-cubic source. -/
noncomputable def scalarDensity (γ H v K KX : ℝ) : ℝ :=
  2 * X v * KX - K + 6 * X v * v * H * γ

/-- Homogeneous pressure specialized from the prescribed constant-cubic source. -/
noncomputable def scalarPressure (γ v vdot K : ℝ) : ℝ := K - 2 * X v * γ * vdot

theorem source_enthalpy {γ M H v vdot K KX : ℝ} (hM : M ≠ 0) (hH : H ≠ 0) :
    enthalpy M H (scalarDensity γ H v K KX) (scalarPressure γ v vdot K) =
      uValue M H v KX + 3 * bValue γ M H v - JValue γ M H v vdot := by
  unfold enthalpy scalarDensity scalarPressure uValue bValue JValue X
  field_simp [hM, hH]
  ring

theorem wrong_sign_u {M H v KX : ℝ} (hKX : KX ≤ 0) : uValue M H v KX ≤ 0 := by
  unfold uValue
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  exact mul_nonpos_of_nonneg_of_nonpos (by unfold X; positivity) hKX

theorem braiding_proper_time {γ M t vdot Hdot : ℝ} {v H : ℝ → ℝ}
    (hM : M ≠ 0) (hH0 : H t ≠ 0) (hv : HasDerivAt v vdot t)
    (hH : HasDerivAt H Hdot t) :
    HasDerivAt (fun s => bValue γ M (H s) (v s))
      (H t * (3 * JValue γ M (H t) (v t) vdot - epsilon (H t) Hdot * bValue γ M (H t) (v t))) t := by
  have hd : M ^ 2 * H t ≠ 0 := mul_ne_zero (pow_ne_zero _ hM) hH0
  have hquot := ((hv.fun_pow 3).const_mul γ).div (hH.const_mul (M ^ 2)) hd
  convert hquot using 1
  norm_num [JValue, epsilon, bValue]
  field_simp [hM, hH0]

noncomputable def efold (a : ℝ → ℝ) (t : ℝ) : ℝ := Real.log (a t)

theorem efold_proper_time {a H : ℝ → ℝ} {t : ℝ} (ha : 0 < a t)
    (hadot : HasDerivAt a (H t * a t) t) : HasDerivAt (efold a) (H t) t := by
  have hlog := (Real.hasDerivAt_log ha.ne').comp t hadot
  convert hlog using 1
  rw [← mul_assoc, mul_comm (a t)⁻¹ (H t), mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

theorem efold_rate {f a H : ℝ → ℝ} {t fdot : ℝ} (hh : H t ≠ 0)
    (hN : HasDerivAt (efold a) (H t) t) (hf : HasDerivAt f fdot t) :
    deriv f t / deriv (efold a) t = fdot / H t ∧
      (H t * (fdot / H t) = fdot) := by
  rw [hf.deriv, hN.deriv]
  constructor
  · rfl
  · field_simp [hh]

/-- If a continuous local inverse clock is available, the reparametrized
braiding has the stated actual derivative with respect to the e-fold. -/
theorem braiding_efold_chart {γ M t vdot Hdot : ℝ} {v H a T : ℝ → ℝ}
    (hM : M ≠ 0) (hH0 : H t ≠ 0) (hv : HasDerivAt v vdot t)
    (hH : HasDerivAt H Hdot t) (hN : HasDerivAt (efold a) (H t) t)
    (hT : T (efold a t) = t) (hTcont : ContinuousAt T (efold a t))
    (hinv : ∀ᶠ n in 𝓝 (efold a t), efold a (T n) = n) :
    HasDerivAt (fun n => bValue γ M (H (T n)) (v (T n)))
      (3 * JValue γ M (H t) (v t) vdot - epsilon (H t) Hdot * bValue γ M (H t) (v t))
      (efold a t) := by
  have hlocal : HasDerivAt (efold a) (H t) (T (efold a t)) := by
    simpa only [hT] using hN
  have hTd := HasDerivAt.of_local_left_inverse hTcont hlocal hH0 hinv
  have hb := braiding_proper_time (γ := γ) hM hH0 hv hH
  have hbT : HasDerivAt (fun s => bValue γ M (H s) (v s))
      (H t * (3 * JValue γ M (H t) (v t) vdot - epsilon (H t) Hdot * bValue γ M (H t) (v t)))
      (T (efold a t)) := by simpa only [hT] using hb
  convert hbT.comp (efold a t) hTd using 1
  field_simp [hH0]

/-- The dimensionful Raychaudhuri relation is an independent physical premise. -/
theorem raychaudhuri_normalization {M H Hdot ρ p ρext pext : ℝ}
    (hM : M ≠ 0) (hH : H ≠ 0)
    (friedmann : -2 * M ^ 2 * Hdot = (ρ + p) + (ρext + pext)) :
    -2 * epsilon H Hdot = enthalpy M H ρ p + enthalpy M H ρext pext := by
  unfold epsilon enthalpy
  field_simp [hM, hH]
  nlinarith only [friedmann]

/-- The prescribed perturbation numerator reduces to the pointwise expression
when the dimensionless Friedmann identity supplies the scalar enthalpy. -/
theorem sound_from_friedmann {b bN ε e h q : ℝ}
    (friedmann : -2 * ε = h + e)
    (sound : q = (2 - b) * (-ε + b / 2) + bN - e) :
    q = bN + (1 + ε) * b - b ^ 2 / 2 + h := by
  rw [sound]
  linarith only [friedmann]

end LocalEnthalpy
