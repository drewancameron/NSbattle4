module

public import RefreshBackwardEquation
public import RefreshNoiseMoment
public import RefreshBirthKernel
import all BackwardNoiseEquation

/-! # The forward equation for the completed backward driving field (G2T.51) -/

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory

namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem generator_measurable_bound {v : ℝ} (hv : 0 < v)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Measurable (refreshBackwardGenerator M S.moves v f) ∧ ∀ x, |refreshBackwardGenerator M S.moves v f x| ≤ 2*C := by
  have hG : Measurable (fun p : Unit × Point d => refreshBackwardGenerator M S.moves v f p.2) :=
    measurable_refreshOrderedResponse_param M S.moves S.markov_moves
      (u := fun (_ : Unit) (_ : Fin 1) => v) (fun _ => measurable_const) (fun _ _ => hv)
      (f := fun _ => f) (hf.comp measurable_snd)
  have hr : r v ∈ Ioo (0:ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hv)⟩
  exact ⟨hG.comp ((measurable_const (a := ())).prodMk measurable_id),
    abs_refreshBackwardGenerator_le M S.moves S.markov_moves v hb (abs_tau_le_of_unit M (surface_unit_of_model M _ hr) hb)⟩

private theorem backward_test_measurable_bound {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Measurable (refreshBackward M S.moves s t f) ∧ ∀ x, |refreshBackward M S.moves s t f x| ≤ C * Real.exp (2*(t-s)) :=
  ⟨(refreshBackwardRegular_of_model M S.moves S.markov_moves t f hf ⟨C,hb⟩ s t hs hst le_rfl).1,
    S.abs_backward_le_exp hs hst hb⟩

/-- The terminal-time integral equation can be evaluated against any finite
physical measure. The generator is integrated on the ordered time interval. -/
theorem integral_backward_eq_add_integral_generator (μ : Measure (Point d))
    [IsFiniteMeasure μ] {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    let g v := refreshBackward M S.moves s v (refreshBackwardGenerator M S.moves v f)
    IntervalIntegrable (fun v => ∫ x, g v x ∂μ) volume s t ∧
    (∫ x, refreshBackward M S.moves s t f x ∂μ) = (∫ x, f x ∂μ) + ∫ v in s..t, ∫ x, g v x ∂μ := by
  intro g
  rcases eq_or_lt_of_le hst with rfl | hst'
  · simp [refreshBackward_eq_of_le M S.moves le_rfl]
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
  have hA : Measurable (fun p : ℝ × Point d => refreshBackwardGenerator M S.moves (q p.1) f p.2) :=
    measurable_refreshOrderedResponse_param M S.moves S.markov_moves (k := 1) (u := fun v _ => q v)
      (fun _ => hq) (fun v _ => hs.trans_lt (hsq v)) (f := fun _ => f) (hf.comp measurable_snd)
  have hB v := (S.generator_measurable_bound (hs.trans_lt (hsq v)) hf hb).2
  have hg : Measurable (fun p : ℝ × Point d => g (q p.1) p.2) :=
    measurable_refreshBackward_param M S.moves S.markov_moves measurable_const (hq.comp measurable_fst) (fun _ => hs)
      measurable_snd (f := fun p => refreshBackwardGenerator M S.moves (q p.1) f)
      (hA.comp (measurable_fst.fst.prodMk measurable_snd))
  let mT := volume.restrict (Ioo s t)
  have hi : Integrable (fun p : ℝ × Point d => g (q p.1) p.2) (mT.prod μ) := by
    apply Integrable.of_bound hg.aestronglyMeasurable (2*C*Real.exp (2*(t-s)))
    apply ae_of_all
    intro p
    refine (S.abs_backward_le_exp hs (hsq p.1).le (hB p.1) p.2).trans ?_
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
  rw [S.backward_eq_add_integral_generator hs hst hf hb x, intervalIntegral.integral_of_le hst,
    integral_Ioc_eq_integral_Ioo]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo (fun v hv => by simp only [q, ite_eq_left hv, g])

private theorem backward_measure_pair (μ ν : Measure (Point d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (E : (Point d → ℝ) → ℝ)
    (hE : ∀ {g : Point d → ℝ}, Measurable g → ∀ {B : ℝ}, (∀ x, |g x| ≤ B) →
      E g = (∫ x, g x ∂μ) - ∫ x, g x ∂ν)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    let g v := refreshBackward M S.moves s v (refreshBackwardGenerator M S.moves v f)
    IntervalIntegrable (fun v => E (g v)) volume s t ∧
    E (refreshBackward M S.moves s t f) = E f + ∫ v in s..t, E (g v) := by
  intro g
  obtain ⟨hμ,eμ⟩ := S.integral_backward_eq_add_integral_generator μ hs hst hf hb
  obtain ⟨hν,eν⟩ := S.integral_backward_eq_add_integral_generator ν hs hst hf hb
  have he : EqOn (fun v => E (g v)) (fun v => (∫ x, g v x ∂μ) - ∫ x, g v x ∂ν) (Ioo s t) := by
    intro v hv
    obtain ⟨ha,ba⟩ := S.generator_measurable_bound (hs.trans_lt hv.1) hf hb
    obtain ⟨hg,bg⟩ := S.backward_test_measurable_bound hs hv.1.le ha ba
    exact hE hg bg
  have hb' := S.backward_test_measurable_bound hs hst hf hb
  refine ⟨(hμ.sub hν).congr_uIoo (uIoo_of_le hst ▸ he.symm), ?_⟩
  rw [hE hb'.1 hb'.2, hE hf hb, eμ, eν, intervalIntegral.integral_congr_Ioo_of_le hst he,
    intervalIntegral.integral_sub hμ hν]
  ring

private theorem initial_backward_eq (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    let E (g : Point d → ℝ) := S.liveMean n ω 0 g - ∫ x, g x ∂M.prior
    let g v := refreshBackward M S.moves 0 v (refreshBackwardGenerator M S.moves v f)
    IntervalIntegrable (fun v => E (g v)) volume 0 t ∧
    E (refreshBackward M S.moves 0 t f) = E f + ∫ v in 0..t, E (g v) := by
  intro E g
  apply S.backward_measure_pair (recordMeasureAt M n ω 0) M.prior E _ le_rfl ht hf hb
  intro h hh B b
  rw [integral_recordMeasureAt_bounded M n ω le_rfl hh b]
  simp [E, NestedSampling.recordAt, NestedSampling.recordMean, completed]
  rfl

private theorem innovation_backward_eq (n j : ℕ)
    (ω : Noise M.toSamplerData n) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    let E (g : Point d → ℝ) := S.birthInnovation n j g ω
    let g v := refreshBackward M S.moves s v (refreshBackwardGenerator M S.moves v f)
    IntervalIntegrable (fun v => E (g v)) volume s t ∧
    E (refreshBackward M S.moves s t f) = E f + ∫ v in s..t, E (g v) := by
  intro E g
  apply S.backward_measure_pair (Measure.dirac (S.birth n ω (j+1)))
    (S.survivorKernel n (S.live n ω j,(ω.2 j).1)) E _ hs hst hf hb
  intro h hh B b
  rw [integral_dirac, S.integral_survivorKernel n _ _ _ hh b]
  rfl

/-- G2T.51 on each realized row. Each event enters at its completed time
(j+1)/N, where its backward test starts. The initial term uses the same run. -/
theorem backwardNoise_eq_initial_add_completed_add_integral (n : ℕ)
    (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    IntervalIntegrable (fun v => S.backwardNoise v (refreshBackwardGenerator M S.moves v f) n ω) volume 0 t ∧
    S.backwardNoise t f n ω = Real.sqrt (population n) *
      (S.liveMean n ω 0 f - ∫ x, f x ∂M.prior) +
      S.birthNoiseSum n f (completed n t) ω / Real.sqrt (population n) +
      ∫ v in 0..t, S.backwardNoise v (refreshBackwardGenerator M S.moves v f) n ω := by
  let N := population n
  have hN : 0 < N := by dsimp [N,population]; positivity
  let J := Finset.range (completed n t)
  let a (j : ℕ) := ((j+1:ℕ) : ℝ) / N
  let A (v : ℝ) := refreshBackwardGenerator M S.moves v f
  let I (g : Point d → ℝ) := S.liveMean n ω 0 g - ∫ x, g x ∂M.prior
  let init (v : ℝ) := I (refreshBackward M S.moves 0 v (A v))
  let F (j : ℕ) (v : ℝ) := S.birthInnovation n j (refreshBackward M S.moves (a j) v (A v)) ω
  let P (j : ℕ) (v : ℝ) := if a j ≤ v then F j v else 0
  have hclock (j : ℕ) (v : ℝ) : a j ≤ v ↔ j < completed n v := by
    rw [show j < completed n v ↔ j+1 ≤ ⌊N*v⌋₊ from Iff.rfl,
      Nat.le_floor_iff' (Nat.succ_ne_zero _), mul_comm N v]
    exact div_le_iff₀ hN
  have ha (j) : 0 ≤ a j := div_nonneg (Nat.cast_nonneg _) hN.le
  have hinit : IntervalIntegrable init volume 0 t ∧
      I (refreshBackward M S.moves 0 t f) = I f + ∫ v in 0..t, init v := S.initial_backward_eq n ω ht hf hb
  have hP (j) (hj : j ∈ J) : IntervalIntegrable (P j) volume 0 t ∧
      S.birthInnovation n j (refreshBackward M S.moves (a j) t f) ω =
        S.birthInnovation n j f ω + ∫ v in 0..t, P j v := by
    have h := (hclock j t).mpr (Finset.mem_range.mp hj)
    obtain ⟨hi,he⟩ := S.innovation_backward_eq n j ω (ha j) h hf hb
    obtain ⟨hi',he'⟩ := integrate_from_event (ha j) h hi
    exact ⟨hi',he.trans (congrArg (_ + ·) he'.symm)⟩
  have heq (v : ℝ) (hv : v ∈ Icc 0 t) : S.backwardNoise v (A v) n ω =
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
  have hsumEq : (∑ j ∈ J, S.birthInnovation n j (refreshBackward M S.moves (a j) t f) ω) =
      (∑ j ∈ J, S.birthInnovation n j f ω) + ∑ j ∈ J, ∫ v in 0..t, P j v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j hj => (hP j hj).2)
  rw [intervalIntegral.integral_congr_Ioo_of_le ht eq', intervalIntegral.integral_add hi hb',
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_finsetSum (fun j hj => (hP j hj).1)]
  change Real.sqrt N * I (refreshBackward M S.moves 0 t f) +
      (∑ j ∈ J, S.birthInnovation n j (refreshBackward M S.moves (a j) t f) ω) / Real.sqrt N =
    Real.sqrt N * I f + (∑ j ∈ J, S.birthInnovation n j f ω) / Real.sqrt N +
      (Real.sqrt N * (∫ v in 0..t, init v) + _ / Real.sqrt N)
  rw [hinit.2, hsumEq]
  ring

/-- Subtract G2T.51 from G2T.54 before iterating at fixed terminal time. -/
theorem centeredRecord_sub_backwardNoise_eq_residual_add_integral (n : ℕ)
    (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    S.centeredRecord n ω t f - S.backwardNoise t f n ω = S.recordComparisonResidual n ω t f +
      ∫ v in 0..t, S.centeredRecord n ω v (refreshBackwardGenerator M S.moves v f) -
        S.backwardNoise v (refreshBackwardGenerator M S.moves v f) n ω := by
  obtain ⟨hi,he⟩ := S.backwardNoise_eq_initial_add_completed_add_integral n ω ht hf hb
  rw [recordComparisonResidual,
    intervalIntegral.integral_sub (S.intervalIntegrable_centeredRecord_generator n ω ht hf hb) hi, he]
  ring

end NestedSampling.RefreshSchedule
