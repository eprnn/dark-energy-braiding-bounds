import CardPProof

namespace PSweep

open Set MeasureTheory
open scoped BigOperators

inductive AmplitudeClass
  | U
  | C1

def AmplitudeOK (cls : AmplitudeClass) (b : ℝ) : Prop :=
  match cls with
  | .U => 0 < 2 - b
  | .C1 => |b| ≤ 1

def Admissible {ι β : Type*}
    (window : Set ι) (regular : (ι → ℝ) → Prop)
    (q : β → (ι → ℝ) → ι → ℝ) (R : ℝ) (cls : AmplitudeClass)
    (E : β) (b : ι → ℝ) : Prop :=
  regular b ∧ ∀ a ∈ window, 0 < q E b a ∧ |b a| ≤ R * q E b a ∧ AmplitudeOK cls (b a)

def Compatible {β γ : Type*} (conserved : β → Prop) (admissible : β → γ → Prop) : Prop :=
  ∃ b, ∀ E, conserved E → admissible E b

def Excluded {β γ : Type*} (conserved : β → Prop) (admissible : β → γ → Prop) : Prop :=
  ∀ E, conserved E → ¬ ∃ b, admissible E b

theorem admissible_ratio_mono {ι β : Type*} {window : Set ι}
    {regular : (ι → ℝ) → Prop} {q : β → (ι → ℝ) → ι → ℝ}
    {R₁ R₂ : ℝ} {cls : AmplitudeClass} {E : β} {b : ι → ℝ} (hR : R₁ ≤ R₂) :
    Admissible window regular q R₁ cls E b → Admissible window regular q R₂ cls E b := by
  intro h
  refine ⟨h.1, ?_⟩
  intro a ha
  obtain ⟨hq, hcap, hamp⟩ := h.2 a ha
  exact ⟨hq, hcap.trans (mul_le_mul_of_nonneg_right hR hq.le), hamp⟩

theorem admissible_C1_subset_U {ι β : Type*} {window : Set ι}
    {regular : (ι → ℝ) → Prop} {q : β → (ι → ℝ) → ι → ℝ}
    {R : ℝ} {E : β} {b : ι → ℝ} :
    Admissible window regular q R .C1 E b → Admissible window regular q R .U E b := by
  intro h
  refine ⟨h.1, ?_⟩
  intro a ha
  obtain ⟨hq, hcap, hamp⟩ := h.2 a ha
  refine ⟨hq, hcap, ?_⟩
  change |b a| ≤ 1 at hamp
  change 0 < 2 - b a
  have hle : b a ≤ 1 := (le_abs_self _).trans hamp
  linarith

theorem evidence_mono {β γ : Type*} {conserved : β → Prop}
    {A B : β → γ → Prop} (hAB : ∀ E b, A E b → B E b) :
    (Excluded conserved B → Excluded conserved A) ∧
    (Compatible conserved A → Compatible conserved B) := by
  constructor
  · intro h E hE hex
    obtain ⟨b, hb⟩ := hex
    exact h E hE ⟨b, hAB E b hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, fun E hE => hAB E b (hb E hE)⟩

theorem ratio_evidence_mono {ι β : Type*} {window : Set ι}
    {regular : (ι → ℝ) → Prop} {q : β → (ι → ℝ) → ι → ℝ}
    {conserved : β → Prop} {R₁ R₂ : ℝ} {cls : AmplitudeClass} (hR : R₁ ≤ R₂) :
    (Excluded conserved (Admissible window regular q R₂ cls) →
      Excluded conserved (Admissible window regular q R₁ cls)) ∧
    (Compatible conserved (Admissible window regular q R₁ cls) →
      Compatible conserved (Admissible window regular q R₂ cls)) :=
  evidence_mono (fun _ _ => admissible_ratio_mono hR)

theorem amplitude_evidence_mono {ι β : Type*} {window : Set ι}
    {regular : (ι → ℝ) → Prop} {q : β → (ι → ℝ) → ι → ℝ}
    {conserved : β → Prop} {R : ℝ} :
    (Excluded conserved (Admissible window regular q R .U) →
      Excluded conserved (Admissible window regular q R .C1)) ∧
    (Compatible conserved (Admissible window regular q R .C1) →
      Compatible conserved (Admissible window regular q R .U)) :=
  evidence_mono (fun _ _ => admissible_C1_subset_U)

theorem weighted_count_mono {α : Type*} (sample : Finset α) (weight : α → ℝ)
    {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (hweight : ∀ i ∈ sample, 0 ≤ weight i) (hPQ : ∀ i ∈ sample, P i → Q i) :
    (∑ i ∈ sample, if P i then weight i else 0) ≤
      (∑ i ∈ sample, if Q i then weight i else 0) := by
  apply Finset.sum_le_sum
  intro i hi
  by_cases hp : P i
  · simp [hp, hPQ i hi hp]
  · by_cases hq : Q i <;> simp [hp, hq, hweight i hi]

noncomputable def clippedPenalty (d T : ℝ) : ℝ :=
  let x := min T (max 0 d)
  d * x - x ^ 2 / 2

theorem clippedPenalty_upper {d T x : ℝ} (hT : 0 ≤ T) (hx : 0 ≤ x) (hxT : x ≤ T) :
    d * x - x ^ 2 / 2 ≤ clippedPenalty d T := by
  unfold clippedPenalty
  rcases le_or_gt d 0 with hd | hd
  · simp only [max_eq_left hd, min_eq_right hT, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_div, sub_zero]
    linarith only [mul_nonpos_of_nonpos_of_nonneg hd hx, sq_nonneg x]
  · rw [max_eq_right hd.le]
    rcases le_or_gt d T with hmid | hhi
    · rw [min_eq_right hmid]
      nlinarith only [sq_nonneg (x - d)]
    · rw [min_eq_left hhi.le]
      have hprod : 0 ≤ (T - x) * (2 * d - T - x) :=
        mul_nonneg (sub_nonneg.mpr hxT) (by linarith)
      nlinarith only [hprod]

theorem clippedPenalty_nonneg {d T : ℝ} (hT : 0 ≤ T) : 0 ≤ clippedPenalty d T := by
  simpa using clippedPenalty_upper (d := d) hT (x := 0) le_rfl hT

noncomputable def flux (E b v : ℝ → ℝ) (a : ℝ) : ℝ :=
  v a ^ 2 * a * E a * b a

noncomputable def fluxDerivative (a E Ep b bp v vp : ℝ) : ℝ :=
  2 * v * vp * a * E * b + v ^ 2 * (E + a * Ep) * b + v ^ 2 * a * E * bp

open CardPProof

theorem capped_compact_pointwise
    {a E Ep b bp v vp S R B : ℝ}
    (ha : 0 < a) (hE : 0 < E) (hR : 0 < R) (hB : 0 ≤ B) (hv : 0 ≤ v)
    (hamb : |b| ≤ B) (hcap : |b| ≤ R * q_BS_ext a E Ep 1 0 b bp S) :
    let D := -(2 * (a * Ep / E)) - S
    0 ≤ fluxDerivative a E Ep b bp v vp +
        E * (v ^ 2 * D + clippedPenalty (2 * a * |vp| - v / R) (B * v)) := by
  intro D
  let q := q_BS_ext a E Ep 1 0 b bp S
  let x := |b| * v
  let d := 2 * a * |vp| - v / R
  have hx : 0 ≤ x := mul_nonneg (abs_nonneg _) hv
  have hxT : x ≤ B * v := mul_le_mul_of_nonneg_right hamb hv
  have hpen := clippedPenalty_upper (d := d) (mul_nonneg hB hv) hx hxT
  have hq : |b| / R ≤ q := (div_le_iff₀ hR).2 (by simpa [mul_comm, q] using hcap)
  have hqv := mul_le_mul_of_nonneg_right hq (sq_nonneg v)
  have hsv : -(|vp| * |b|) ≤ vp * b := by
    simpa only [abs_mul] using neg_abs_le (vp * b)
  have hc : 0 ≤ 2 * a * v := by positivity
  have hcross := mul_le_mul_of_nonneg_left hsv hc
  have hxsq : x ^ 2 = b ^ 2 * v ^ 2 := by dsimp [x]; rw [mul_pow, sq_abs]
  have hloss : d * x - x ^ 2 / 2 =
      (2 * a * v) * (|vp| * |b|) - (|b| / R) * v ^ 2 - v ^ 2 * b ^ 2 / 2 := by
    rw [hxsq]
    dsimp [d, x]
    ring
  rw [hloss] at hpen
  have hs : 0 ≤ v ^ 2 * q + v ^ 2 * b ^ 2 / 2 + (2 * a * v) * (vp * b) +
      clippedPenalty d (B * v) := by
    linarith only [hqv, hcross, hpen]
  have hid : fluxDerivative a E Ep b bp v vp + E * (v ^ 2 * D) =
      E * (v ^ 2 * q + v ^ 2 * b ^ 2 / 2 + (2 * a * v) * (vp * b)) := by
    dsimp [fluxDerivative, q, q_BS_ext, D]
    field_simp [hE.ne']
    ring
  change 0 ≤ fluxDerivative a E Ep b bp v vp + E * (v ^ 2 * D + clippedPenalty d (B * v))
  calc
    0 ≤ E * (v ^ 2 * q + v ^ 2 * b ^ 2 / 2 + (2 * a * v) * (vp * b) +
        clippedPenalty d (B * v)) := mul_nonneg hE.le hs
    _ = E * (v ^ 2 * q + v ^ 2 * b ^ 2 / 2 + (2 * a * v) * (vp * b)) +
        E * clippedPenalty d (B * v) := by ring
    _ = _ := by rw [← hid]; ring

/-- N is the signed enthalpy drive multiplied by E squared. -/
noncomputable def bandIntegrand (Elo Ehi N a v vp R B : ℝ) : ℝ :=
  Ehi * clippedPenalty (2 * a * |vp| - v / R) (B * v) +
    N * v ^ 2 / (if N < 0 then Ehi else Elo)

theorem bandIntegrand_upper {E Elo Ehi N a v vp R B : ℝ}
    (hElo : 0 < Elo) (hlo : Elo ≤ E) (hhi : E ≤ Ehi) (hB : 0 ≤ B) (hv : 0 ≤ v) :
    E * (v ^ 2 * (N / E ^ 2) + clippedPenalty (2 * a * |vp| - v / R) (B * v)) ≤
      bandIntegrand Elo Ehi N a v vp R B := by
  have hE := lt_of_lt_of_le hElo hlo
  have hexp : E * (v ^ 2 * (N / E ^ 2) + clippedPenalty (2 * a * |vp| - v / R) (B * v)) =
      E * clippedPenalty (2 * a * |vp| - v / R) (B * v) + N * v ^ 2 / E := by
    field_simp [hE.ne']
    ring
  rw [hexp]
  unfold bandIntegrand
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right hhi (clippedPenalty_nonneg (mul_nonneg hB hv))
  · split_ifs with hs
    · have htop := mul_nonpos_of_nonpos_of_nonneg hs.le (sq_nonneg v)
      simpa only [div_eq_mul_inv, one_div, one_mul] using
        mul_le_mul_of_nonpos_left (one_div_le_one_div_of_le hE hhi) htop
    · have htop := mul_nonneg (le_of_not_gt hs) (sq_nonneg v)
      simpa only [div_eq_mul_inv, one_div, one_mul] using
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hElo hlo) htop

theorem flux_hasDerivAt {E b v : ℝ → ℝ} {a Ep bp vp : ℝ}
    (hEd : HasDerivAt E Ep a) (hbd : HasDerivAt b bp a) (hvd : HasDerivAt v vp a) :
    HasDerivAt (flux E b v) (fluxDerivative a (E a) Ep (b a) bp (v a) vp) a := by
  have h1 : HasDerivAt (fun x => v x ^ 2) (2 * v a * vp) a := by
    convert hvd.pow 2 using 1
    ring
  have h2 : HasDerivAt (fun x => x * E x) (E a + a * Ep) a := by
    convert (hasDerivAt_id a).mul hEd using 1
    simp only [id_eq]
    ring
  have hfun : flux E b v = fun x => v x ^ 2 * (x * E x) * b x := by
    ext x
    unfold flux
    ring
  rw [hfun]
  convert (h1.mul h2).mul hbd using 1
  simp only [fluxDerivative, Pi.mul_apply]
  ring

theorem capped_band_piece
    {l r R B : ℝ} {E Ep Elo Ehi S N b bp v vp M : ℝ → ℝ}
    (hl : 0 < l) (hlr : l ≤ r) (hR : 0 < R) (hB : 0 ≤ B)
    (hEc : ContinuousOn E (Icc l r)) (hEpc : ContinuousOn Ep (Icc l r))
    (hbc : ContinuousOn b (Icc l r)) (hbpc : ContinuousOn bp (Icc l r))
    (hvc : ContinuousOn v (Icc l r)) (hvpc : ContinuousOn vp (Icc l r))
    (hEd : ∀ a ∈ Ioo l r, HasDerivAt E (Ep a) a)
    (hbd : ∀ a ∈ Ioo l r, HasDerivAt b (bp a) a)
    (hvd : ∀ a ∈ Ioo l r, HasDerivAt v (vp a) a)
    (hv : ∀ a ∈ Icc l r, 0 ≤ v a) (hb : ∀ a ∈ Icc l r, |b a| ≤ B)
    (hElo : ∀ a ∈ Icc l r, 0 < Elo a)
    (hband : ∀ a ∈ Icc l r, Elo a ≤ E a ∧ E a ≤ Ehi a)
    (hdrive : ∀ a ∈ Icc l r, -(2 * (a * Ep a / E a)) - S a = N a / E a ^ 2)
    (hcap : ∀ a ∈ Icc l r, |b a| ≤ R * q_BS_ext a (E a) (Ep a) 1 0 (b a) (bp a) (S a))
    (hMint : IntervalIntegrable M volume l r)
    (hM : ∀ a ∈ Icc l r, bandIntegrand (Elo a) (Ehi a) (N a) a (v a) (vp a) R B ≤ M a) :
    0 ≤ flux E b v r - flux E b v l + ∫ a in l..r, M a := by
  let f := fun a => fluxDerivative a (E a) (Ep a) (b a) (bp a) (v a) (vp a)
  have hfluxc : ContinuousOn (flux E b v) (Icc l r) := by unfold flux; fun_prop
  have hfc : ContinuousOn f (Icc l r) := by dsimp [f, fluxDerivative]; fun_prop
  have hfint : IntervalIntegrable f volume l r := hfc.intervalIntegrable_of_Icc hlr
  have hfd : ∀ a ∈ Ioo l r, HasDerivAt (flux E b v) (f a) a :=
    fun a ha => flux_hasDerivAt (hEd a ha) (hbd a ha) (hvd a ha)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr hfluxc hfd hfint
  have hnonneg : 0 ≤ ∫ a in l..r, (f a + M a) := by
    apply intervalIntegral.integral_nonneg hlr
    intro a ha
    have he : 0 < E a := (hElo a ha).trans_le (hband a ha).1
    have hp := capped_compact_pointwise (vp := vp a) (hl.trans_le ha.1) he hR hB
      (hv a ha) (hb a ha) (hcap a ha)
    dsimp only at hp
    rw [hdrive a ha] at hp
    have hi := bandIntegrand_upper (N := N a) (vp := vp a) (a := a) (R := R)
      (hElo a ha) (hband a ha).1 (hband a ha).2 hB (hv a ha)
    have hm := hM a ha
    change 0 ≤ fluxDerivative a (E a) (Ep a) (b a) (bp a) (v a) (vp a) + M a
    linarith only [hp, hi, hm]
  rwa [intervalIntegral.integral_add hfint hMint, hftc] at hnonneg

noncomputable def boundaryCharge (B : ℝ) (Ehi v : ℝ → ℝ) (l r : ℝ) : ℝ :=
  B * (l * Ehi l * v l ^ 2 + r * Ehi r * v r ^ 2)

theorem flux_abs_le {E Ehi b v : ℝ → ℝ} {a B : ℝ}
    (ha : 0 ≤ a) (hE : 0 ≤ E a) (hhi : E a ≤ Ehi a) (hB : 0 ≤ B) (hb : |b a| ≤ B) :
    |flux E b v a| ≤ B * (a * Ehi a * v a ^ 2) := by
  unfold flux
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ v a ^ 2 * a * E a)]
  calc
    _ ≤ (v a ^ 2 * a * E a) * B := mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ (v a ^ 2 * a * Ehi a) * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi (by positivity)) hB
    _ = _ := by ring

theorem flux_boundary_le {E Ehi b v : ℝ → ℝ} {l r B : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hEl : 0 ≤ E l) (hEr : 0 ≤ E r)
    (hil : E l ≤ Ehi l) (hir : E r ≤ Ehi r)
    (hB : 0 ≤ B) (hbl : |b l| ≤ B) (hbr : |b r| ≤ B) :
    flux E b v r - flux E b v l ≤ boundaryCharge B Ehi v l r := by
  have hleft := flux_abs_le (v := v) hl hEl hil hB hbl
  have hright := flux_abs_le (v := v) hr hEr hir hB hbr
  unfold boundaryCharge
  linarith only [hleft, hright, le_abs_self (flux E b v r), neg_abs_le (flux E b v l)]

theorem sum_flux_telescope (n : ℕ) (Φ mass : ℕ → ℝ)
    (hstep : ∀ i < n, 0 ≤ Φ (i + 1) - Φ i + mass i) :
    0 ≤ Φ n - Φ 0 + ∑ i ∈ Finset.range n, mass i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi)), hstep n (Nat.lt_succ_self n)]

/-- The mass of each piece can be its local certified upper integral. -/
theorem capped_partition_bound
    {E Ehi b v : ℝ → ℝ} {node mass : ℕ → ℝ} {n : ℕ} {B : ℝ}
    (hl : 0 ≤ node 0) (hr : 0 ≤ node n) (hEl : 0 ≤ E (node 0)) (hEr : 0 ≤ E (node n))
    (hil : E (node 0) ≤ Ehi (node 0)) (hir : E (node n) ≤ Ehi (node n))
    (hB : 0 ≤ B) (hbl : |b (node 0)| ≤ B) (hbr : |b (node n)| ≤ B)
    (hstep : ∀ i < n, 0 ≤ flux E b v (node (i + 1)) - flux E b v (node i) + mass i) :
    0 ≤ boundaryCharge B Ehi v (node 0) (node n) + ∑ i ∈ Finset.range n, mass i := by
  have ht := sum_flux_telescope n (fun i => flux E b v (node i)) mass hstep
  have hb := flux_boundary_le (v := v) hl hr hEl hEr hil hir hB hbl hbr
  dsimp only at ht
  linarith only [ht, hb]

theorem capped_three_piece_bound
    {E Ehi b v : ℝ → ℝ} {l c₁ c₂ r B m₁ m₂ m₃ : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hEl : 0 ≤ E l) (hEr : 0 ≤ E r)
    (hil : E l ≤ Ehi l) (hir : E r ≤ Ehi r)
    (hB : 0 ≤ B) (hbl : |b l| ≤ B) (hbr : |b r| ≤ B)
    (h₁ : 0 ≤ flux E b v c₁ - flux E b v l + m₁)
    (h₂ : 0 ≤ flux E b v c₂ - flux E b v c₁ + m₂)
    (h₃ : 0 ≤ flux E b v r - flux E b v c₂ + m₃) :
    0 ≤ boundaryCharge B Ehi v l r + m₁ + m₂ + m₃ := by
  have hb := flux_boundary_le (v := v) hl hr hEl hEr hil hir hB hbl hbr
  linarith only [h₁, h₂, h₃, hb]

/-- A finite ordered partition with a single continuous trial and piecewise derivative data. -/
theorem capped_band_finite_partition
    {node : ℕ → ℝ} {n : ℕ} {R B : ℝ}
    {E Ep Elo Ehi S N b bp v : ℝ → ℝ} {vp M : ℕ → ℝ → ℝ}
    (h0 : 0 < node 0) (hnode : Monotone node) (hR : 0 < R) (hB : 0 ≤ B)
    (hEc : ContinuousOn E (Icc (node 0) (node n)))
    (hEpc : ContinuousOn Ep (Icc (node 0) (node n)))
    (hbc : ContinuousOn b (Icc (node 0) (node n)))
    (hbpc : ContinuousOn bp (Icc (node 0) (node n)))
    (hvc : ContinuousOn v (Icc (node 0) (node n)))
    (hvpc : ∀ i < n, ContinuousOn (vp i) (Icc (node i) (node (i + 1))))
    (hEd : ∀ a ∈ Ioo (node 0) (node n), HasDerivAt E (Ep a) a)
    (hbd : ∀ a ∈ Ioo (node 0) (node n), HasDerivAt b (bp a) a)
    (hvd : ∀ i < n, ∀ a ∈ Ioo (node i) (node (i + 1)), HasDerivAt v (vp i a) a)
    (hv : ∀ a ∈ Icc (node 0) (node n), 0 ≤ v a)
    (hb : ∀ a ∈ Icc (node 0) (node n), |b a| ≤ B)
    (hElo : ∀ a ∈ Icc (node 0) (node n), 0 < Elo a)
    (hband : ∀ a ∈ Icc (node 0) (node n), Elo a ≤ E a ∧ E a ≤ Ehi a)
    (hdrive : ∀ a ∈ Icc (node 0) (node n), -(2 * (a * Ep a / E a)) - S a = N a / E a ^ 2)
    (hcap : ∀ a ∈ Icc (node 0) (node n),
      |b a| ≤ R * q_BS_ext a (E a) (Ep a) 1 0 (b a) (bp a) (S a))
    (hMint : ∀ i < n, IntervalIntegrable (M i) volume (node i) (node (i + 1)))
    (hM : ∀ i < n, ∀ a ∈ Icc (node i) (node (i + 1)),
      bandIntegrand (Elo a) (Ehi a) (N a) a (v a) (vp i a) R B ≤ M i a) :
    0 ≤ boundaryCharge B Ehi v (node 0) (node n) +
      ∑ i ∈ Finset.range n, ∫ a in node i..node (i + 1), M i a := by
  have h0n : node 0 ≤ node n := hnode (Nat.zero_le n)
  have hl : node 0 ∈ Icc (node 0) (node n) := ⟨le_rfl, h0n⟩
  have hr : node n ∈ Icc (node 0) (node n) := ⟨h0n, le_rfl⟩
  have hEl := (hElo _ hl).trans_le (hband _ hl).1
  have hEr := (hElo _ hr).trans_le (hband _ hr).1
  refine capped_partition_bound h0.le (h0.le.trans h0n) hEl.le hEr.le
    (hband _ hl).2 (hband _ hr).2 hB (hb _ hl) (hb _ hr) ?_
  intro i hi
  have hli : node 0 ≤ node i := hnode (Nat.zero_le i)
  have hsi : node (i + 1) ≤ node n := hnode (Nat.succ_le_of_lt hi)
  have hcc := Icc_subset_Icc hli hsi
  have hoo := Ioo_subset_Ioo hli hsi
  exact capped_band_piece (h0.trans_le hli) (hnode (Nat.le_succ i)) hR hB
    (hEc.mono hcc) (hEpc.mono hcc) (hbc.mono hcc) (hbpc.mono hcc) (hvc.mono hcc) (hvpc i hi)
    (fun a ha => hEd a (hoo ha)) (fun a ha => hbd a (hoo ha)) (hvd i hi)
    (fun a ha => hv a (hcc ha)) (fun a ha => hb a (hcc ha)) (fun a ha => hElo a (hcc ha))
    (fun a ha => hband a (hcc ha)) (fun a ha => hdrive a (hcc ha)) (fun a ha => hcap a (hcc ha))
    (hMint i hi) (hM i hi)

#print axioms ratio_evidence_mono
#print axioms amplitude_evidence_mono
#print axioms weighted_count_mono
#print axioms clippedPenalty_upper
#print axioms capped_compact_pointwise
#print axioms bandIntegrand_upper
#print axioms capped_band_piece
#print axioms capped_partition_bound
#print axioms capped_three_piece_bound
#print axioms capped_band_finite_partition

end PSweep
