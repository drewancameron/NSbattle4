module

public import BackwardEquation
public import BackwardNoiseMoment
public import BirthPredictionMass
public import CenteredRecordRecursion

/-! # The forward equation for the completed backward driving field (G2T.51) -/

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory

namespace NestedSampling
variable {d : ℕ}

private theorem generator_measurable_bound (M : Model d) {v : ℝ} (hv : 0 < v)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Measurable (backwardGenerator M v f) ∧ ∀ x, |backwardGenerator M v f x| ≤ 2*C := by
  obtain ⟨m,hm⟩ := M.minimum_zero
  have hG : Measurable (fun p : Unit × Point d => backwardGenerator M v f p.2) :=
    measurable_orderedResponse_of_angular M hm (fun a g _ _ => M.tau_eq_massAngularTrace hm a g)
      (u := fun (_ : Unit) (_ : Fin 1) => v) (fun _ => measurable_const) (fun _ _ => hv) hf hb
  have hr : r v ∈ Ioo (0:ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hv)⟩
  exact ⟨hG.comp ((measurable_const (a := ())).prodMk measurable_id),
    abs_backwardGenerator_le M v hb (abs_tau_le_of_unit M (surface_unit_of_model M _ hr) hb)⟩

private theorem backward_test_measurable_bound (M : Model d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Measurable (backward M s t f) ∧ ∀ x, |backward M s t f x| ≤ C * Real.exp (2*(t-s)) :=
  ⟨(backwardRegular_of_model M t f hf ⟨C,hb⟩ s t hs hst le_rfl).1,
    abs_backward_le_exp M hs hst hb⟩

/-- The terminal-time integral equation can be evaluated against any finite
physical measure. The generator is integrated on the ordered time interval. -/
theorem integral_backward_eq_add_integral_generator (M : Model d) (μ : Measure (Point d))
    [IsFiniteMeasure μ] {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    let g v := backward M s v (backwardGenerator M v f)
    IntervalIntegrable (fun v => ∫ x, g v x ∂μ) volume s t ∧
    (∫ x, backward M s t f x ∂μ) = (∫ x, f x ∂μ) + ∫ v in s..t, ∫ x, g v x ∂μ := by
  intro g
  rcases eq_or_lt_of_le hst with rfl | hst'
  · simp [backward_eq_of_le M le_rfl]
  let q (v : ℝ) := if v ∈ Ioo s t then v else t
  have hq : Measurable q := Measurable.ite measurableSet_Ioo measurable_id measurable_const
  have hsq (v) : s < q v := by
    dsimp [q]
    split_ifs with h
    · exact h.1
    · exact hst'
  have hqt (v) : q v ≤ t := by
    dsimp [q]
    split_ifs with h
    · exact h.2.le
    · rfl
  obtain ⟨m,hm⟩ := M.minimum_zero
  have hτ := fun (a : Ioo (0:ℝ) 1) (f : Point d → ℝ) (_ : Measurable f)
      (_ : ∃ B : ℝ, ∀ x, |f x| ≤ B) => M.tau_eq_massAngularTrace hm a f
  have hA : Measurable (fun p : ℝ × Point d => backwardGenerator M (q p.1) f p.2) :=
    measurable_orderedResponse_of_angular M hm hτ (k := 1) (u := fun v _ => q v)
      (fun _ => hq) (fun v _ => hs.trans_lt (hsq v)) hf hb
  have hB v := (generator_measurable_bound M (hs.trans_lt (hsq v)) hf hb).2
  have hg : Measurable (fun p : ℝ × Point d => g (q p.1) p.2) :=
    measurable_backward_param M hm hτ measurable_const (hq.comp measurable_fst) (fun _ => hs)
      measurable_snd (hA.comp (measurable_fst.fst.prodMk measurable_snd)) (fun p => hB p.1)
  let mT := volume.restrict (Ioo s t)
  have hi : Integrable (fun p : ℝ × Point d => g (q p.1) p.2) (mT.prod μ) := by
    apply Integrable.of_bound hg.aestronglyMeasurable (2*C*Real.exp (2*(t-s)))
    apply ae_of_all
    intro p
    refine (abs_backward_le_exp M hs (hsq p.1).le (hB p.1) p.2).trans ?_
    have hC := (abs_nonneg _).trans (hb 0)
    gcongr
    exact hqt _
  have he : EqOn (fun v => ∫ x, g (q v) x ∂μ) (fun v => ∫ x, g v x ∂μ) (Ioo s t) :=
    fun _ hv => by simp only [q, ite_eq_left hv]
  have hi' : IntegrableOn (fun v => ∫ x, g v x ∂μ) (Ioo s t) :=
    IntegrableOn.congr_fun hi.integral_prod_left he measurableSet_Ioo
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mpr hi', ?_⟩
  rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo, ← setIntegral_congr_fun measurableSet_Ioo he,
    integral_integral_swap hi, ← integral_add (Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all μ hb))
      hi.integral_prod_right]
  apply integral_congr_ae (ae_of_all μ _)
  intro x
  rw [backward_eq_add_integral_generator M hs hst hf hb x, intervalIntegral.integral_of_le hst,
    integral_Ioc_eq_integral_Ioo]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo (fun v hv => by simp only [q, ite_eq_left hv, g])

private theorem backward_measure_pair (M : Model d) (μ ν : Measure (Point d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (E : (Point d → ℝ) → ℝ)
    (hE : ∀ {g : Point d → ℝ}, Measurable g → ∀ {B : ℝ}, (∀ x, |g x| ≤ B) →
      E g = (∫ x, g x ∂μ) - ∫ x, g x ∂ν)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    let g v := backward M s v (backwardGenerator M v f)
    IntervalIntegrable (fun v => E (g v)) volume s t ∧
    E (backward M s t f) = E f + ∫ v in s..t, E (g v) := by
  intro g
  obtain ⟨hμ,eμ⟩ := integral_backward_eq_add_integral_generator M μ hs hst hf hb
  obtain ⟨hν,eν⟩ := integral_backward_eq_add_integral_generator M ν hs hst hf hb
  have he : EqOn (fun v => E (g v)) (fun v => (∫ x, g v x ∂μ) - ∫ x, g v x ∂ν) (Ioo s t) := by
    intro v hv
    obtain ⟨ha,ba⟩ := generator_measurable_bound M (hs.trans_lt hv.1) hf hb
    obtain ⟨hg,bg⟩ := backward_test_measurable_bound M hs hv.1.le ha ba
    exact hE hg bg
  have hb' := backward_test_measurable_bound M hs hst hf hb
  refine ⟨(hμ.sub hν).congr_uIoo (uIoo_of_le hst ▸ he.symm), ?_⟩
  rw [hE hb'.1 hb'.2, hE hf hb, eμ, eν, intervalIntegral.integral_congr_Ioo_of_le hst he,
    intervalIntegral.integral_sub hμ hν]
  ring

private theorem initial_backward_eq (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    let E (g : Point d → ℝ) := liveMean M.toSamplerData n ω 0 g - ∫ x, g x ∂M.prior
    let g v := backward M 0 v (backwardGenerator M v f)
    IntervalIntegrable (fun v => E (g v)) volume 0 t ∧
    E (backward M 0 t f) = E f + ∫ v in 0..t, E (g v) := by
  intro E g
  apply backward_measure_pair M (recordMeasureAt M n ω 0) M.prior E _ le_rfl ht hf hb
  intro h hh B b
  rw [integral_recordMeasureAt_bounded M n ω le_rfl hh b]
  simp [E, recordAt, recordMean, completed]

private theorem innovation_backward_eq (M : Model d) (n j : ℕ)
    (ω : Noise M.toSamplerData n) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    let E (g : Point d → ℝ) := birthInnovation M.toSamplerData n j g ω
    let g v := backward M s v (backwardGenerator M v f)
    IntervalIntegrable (fun v => E (g v)) volume s t ∧
    E (backward M s t f) = E f + ∫ v in s..t, E (g v) := by
  intro E g
  let D := M.toSamplerData
  let (v : ℝ) : IsMarkovKernel (metropolisKernel D v ^ D.T) := kernelPower_markov _ _
  let : IsFiniteMeasure (survivorBirthMeasure D n j ω) := by unfold survivorBirthMeasure; infer_instance
  apply backward_measure_pair M (Measure.dirac (birth D n ω (j+1))) (survivorBirthMeasure D n j ω)
    E _ hs hst hf hb
  intro h hh B b
  rw [integral_dirac, integral_survivorBirthMeasure D n j ω hh b]
  rfl

private theorem integrate_from_event {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume s t) :
    let F v := if s ≤ v then g v else 0
    IntervalIntegrable F volume 0 t ∧ (∫ v in 0..t, F v) = ∫ v in s..t, g v := by
  intro F
  have hleft : EqOn F (fun _ => 0) (Ioo 0 s) := fun v hv => ite_eq_right (not_le.mpr hv.2)
  have hright : EqOn F g (Ioo s t) := fun v hv => ite_eq_left hv.1.le
  have h₁ := (intervalIntegrable_const (μ := volume) (c := (0:ℝ))).congr_uIoo
    (uIoo_of_le hs ▸ hleft.symm)
  have h₂ := hg.congr_uIoo (uIoo_of_le hst ▸ hright.symm)
  refine ⟨h₁.trans h₂, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    intervalIntegral.integral_congr_Ioo_of_le hs hleft,
    intervalIntegral.integral_congr_Ioo_of_le hst hright]
  simp

/-- G2T.51 on each realized row. Each event enters at its completed time
(j+1)/N, where its backward test starts. The initial term uses the same run. -/
theorem backwardNoise_eq_initial_add_completed_add_integral (M : Model d) (n : ℕ)
    (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    IntervalIntegrable (fun v => backwardNoise M v (backwardGenerator M v f) n ω) volume 0 t ∧
    backwardNoise M t f n ω = Real.sqrt (population n) *
      (liveMean M.toSamplerData n ω 0 f - ∫ x, f x ∂M.prior) +
      birthNoiseSum M.toSamplerData n f (completed n t) ω / Real.sqrt (population n) +
      ∫ v in 0..t, backwardNoise M v (backwardGenerator M v f) n ω := by
  let N := population n
  have hN : 0 < N := by dsimp [N,population]; positivity
  let D := M.toSamplerData
  let J := Finset.range (completed n t)
  let a (j : ℕ) := ((j+1:ℕ) : ℝ) / N
  let A (v : ℝ) := backwardGenerator M v f
  let I (g : Point d → ℝ) := liveMean D n ω 0 g - ∫ x, g x ∂M.prior
  let init (v : ℝ) := I (backward M 0 v (A v))
  let F (j : ℕ) (v : ℝ) := birthInnovation D n j (backward M (a j) v (A v)) ω
  let P (j : ℕ) (v : ℝ) := if a j ≤ v then F j v else 0
  have hclock (j : ℕ) (v : ℝ) : a j ≤ v ↔ j < completed n v := by
    rw [show j < completed n v ↔ j+1 ≤ ⌊N*v⌋₊ from Iff.rfl,
      Nat.le_floor_iff' (Nat.succ_ne_zero _), mul_comm N v]
    exact div_le_iff₀ hN
  have ha (j) : 0 ≤ a j := div_nonneg (Nat.cast_nonneg _) hN.le
  have hinit : IntervalIntegrable init volume 0 t ∧
      I (backward M 0 t f) = I f + ∫ v in 0..t, init v := initial_backward_eq M n ω ht hf hb
  have hP (j) (hj : j ∈ J) : IntervalIntegrable (P j) volume 0 t ∧
      birthInnovation D n j (backward M (a j) t f) ω =
        birthInnovation D n j f ω + ∫ v in 0..t, P j v := by
    have h := (hclock j t).mpr (Finset.mem_range.mp hj)
    obtain ⟨hi,he⟩ := innovation_backward_eq M n j ω (ha j) h hf hb
    obtain ⟨hi',he'⟩ := integrate_from_event (ha j) h hi
    exact ⟨hi',he.trans (congrArg (_ + ·) he'.symm)⟩
  have heq (v : ℝ) (hv : v ∈ Icc 0 t) : backwardNoise M v (A v) n ω =
      Real.sqrt N * init v + (∑ j ∈ J, P j v) / Real.sqrt N := by
    have hsub : Finset.range (completed n v) ⊆ J :=
      Finset.range_mono (Nat.floor_mono (mul_le_mul_of_nonneg_left hv.2 hN.le))
    have hsum : (∑ j ∈ Finset.range (completed n v), F j v) = ∑ j ∈ J, P j v := by
      calc
        _ = ∑ j ∈ Finset.range (completed n v), P j v := by
          apply Finset.sum_congr rfl
          exact fun j hj => (ite_eq_left ((hclock j v).mpr (Finset.mem_range.mp hj))).symm
        _ = _ := Finset.sum_subset hsub (fun j _ hj =>
          ite_eq_right (fun h => hj (Finset.mem_range.mpr ((hclock j v).mp h))))
    exact congrArg (fun y => Real.sqrt N * init v + y / Real.sqrt N) hsum
  have hsum : IntervalIntegrable (fun v => ∑ j ∈ J, P j v) volume 0 t := by
    rw [show (fun v => ∑ j ∈ J, P j v) = ∑ j ∈ J, P j by ext v; simp]
    exact IntervalIntegrable.sum J (fun j hj => (hP j hj).1)
  have hi : IntervalIntegrable (fun v => Real.sqrt N * init v) volume 0 t :=
    hinit.1.const_mul _
  have hb' : IntervalIntegrable (fun v => (∑ j ∈ J, P j v) / Real.sqrt N) volume 0 t := by
    simpa only [div_eq_mul_inv] using hsum.mul_const (Real.sqrt N)⁻¹
  have eq' := fun v (hv : v ∈ Ioo 0 t) => heq v ⟨hv.1.le,hv.2.le⟩
  refine ⟨(hi.add hb').congr_uIoo (uIoo_of_le ht ▸ fun v hv => (eq' v hv).symm), ?_⟩
  have hsumEq : (∑ j ∈ J, birthInnovation D n j (backward M (a j) t f) ω) =
      (∑ j ∈ J, birthInnovation D n j f ω) + ∑ j ∈ J, ∫ v in 0..t, P j v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j hj => (hP j hj).2)
  rw [intervalIntegral.integral_congr_Ioo_of_le ht eq', intervalIntegral.integral_add hi hb',
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_finsetSum (fun j hj => (hP j hj).1)]
  change Real.sqrt N * I (backward M 0 t f) +
      (∑ j ∈ J, birthInnovation D n j (backward M (a j) t f) ω) / Real.sqrt N =
    Real.sqrt N * I f + (∑ j ∈ J, birthInnovation D n j f ω) / Real.sqrt N +
      (Real.sqrt N * (∫ v in 0..t, init v) + _ / Real.sqrt N)
  rw [hinit.2, hsumEq]
  ring

/-- Subtract G2T.51 from G2T.54 before iterating at fixed terminal time. -/
theorem centeredRecord_sub_backwardNoise_eq_residual_add_integral (M : Model d) (n : ℕ)
    (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    centeredRecord M n ω t f - backwardNoise M t f n ω = recordComparisonResidual M n ω t f +
      ∫ v in 0..t, centeredRecord M n ω v (backwardGenerator M v f) -
        backwardNoise M v (backwardGenerator M v f) n ω := by
  obtain ⟨hi,he⟩ := backwardNoise_eq_initial_add_completed_add_integral M n ω ht hf hb
  rw [recordComparisonResidual,
    intervalIntegral.integral_sub (intervalIntegrable_centeredRecord_generator M n ω ht hf hb) hi, he]
  ring

end NestedSampling
