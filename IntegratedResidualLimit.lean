module

public import RecordComparisonLimit

/-! # From the integrated drift estimates to the residuals of G2T.57 -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling
variable {d : ℕ}

/-- On each physical row the completed-innovation residual in G2T.54 is square
integrable at every fixed time and every deterministic bounded Borel test. -/
theorem memLp_recordComparisonResidual (M : Model d) (n : ℕ) {H t : ℝ}
    (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    MemLp (fun ω => recordComparisonResidual M n ω t f) 2 (runLaw M.toSamplerData n) := by
  obtain ⟨hm,B,hbound⟩ := ordered_recordComparisonResidual_regular M n 0 ht hf hb
  let u : Fin 0 → ℝ := 0
  have hu : u ∈ timeSimplex 0 0 t := by simp [timeSimplex,StrictMono]
  have hmR := hm.comp ((measurable_const (a := (⟨u,hu⟩ : timeSimplex 0 0 t))).prodMk measurable_id)
  exact MemLp.of_bound hmR.aestronglyMeasurable B (ae_of_all _ (hbound u hu))

private theorem memLp_residual_difference (M : Model d) (n : ℕ) {H t : ℝ}
    (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    MemLp ((fun ω => recordComparisonResidual M n ω t f) - (fun ω => integratedRecordResidual M H n ω t f))
      2 (runLaw M.toSamplerData n) := by
  let R (ω) := recordComparisonResidual M n ω t f
  let D (ω) := integratedRecordResidual M H n ω t f
  let B := 2*C/Real.sqrt (population n)
  have he : R-D = fun ω => (population n*t-completed n t) *
      birthInnovation M.toSamplerData n (completed n t) f ω / Real.sqrt (population n) := by
    funext ω
    exact (recordComparisonResidual_sub_integrated M n ω ht hf hb).trans
      (scaled_birthNoiseAt_sub_completed M.toSamplerData n ω _ _)
  have hm : Measurable (R-D) := by
    rw [he]
    exact (((measurable_birthInnovation_completed M.toSamplerData n (completed n t) f hf ⟨C,hb⟩).mono
      ((completedFiltration M.toSamplerData n).le _) le_rfl).const_mul _).div_const _
  have hbd (ω) : |(R-D) ω| ≤ B := abs_recordComparisonResidual_sub_integrated_le M n ω ht hf hb
  exact .of_bound hm.aestronglyMeasurable B (ae_of_all _ hbd)

/-- The integrated drift residual in G2T.61 is also a genuine row L² coordinate,
including when the terminal event has fractional weight. -/
theorem memLp_integratedRecordResidual (M : Model d) (n : ℕ) {H t : ℝ}
    (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    MemLp (fun ω => integratedRecordResidual M H n ω t f) 2 (runLaw M.toSamplerData n) := by
  simpa only [sub_sub_cancel] using (memLp_recordComparisonResidual M n ht hf hb).sub
    (memLp_residual_difference M n ht hf hb)

/-- Fractional event interpolation in the row L² norm, with the completed
innovation convention from G2T.54 on the left. -/
theorem lpNorm_recordComparisonResidual_le_integrated (M : Model d) (n : ℕ)
    {H t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) :
    lpNorm (fun ω => recordComparisonResidual M n ω t f) 2 (runLaw M.toSamplerData n) ≤
      lpNorm (fun ω => integratedRecordResidual M H n ω t f) 2 (runLaw M.toSamplerData n) +
        2*C/Real.sqrt (population n) := by
  let μ := runLaw M.toSamplerData n
  let R (ω) := recordComparisonResidual M n ω t f
  let D (ω) := integratedRecordResidual M H n ω t f
  let B := 2*C/Real.sqrt (population n)
  have hB : 0 ≤ B := by have := (abs_nonneg _).trans (hb 0); dsimp [B]; positivity
  have hbd (ω) : |(R-D) ω| ≤ B := abs_recordComparisonResidual_sub_integrated_le M n ω ht hf hb
  have hmem : MemLp (R-D) 2 μ := memLp_residual_difference M n ht hf hb
  have hnorm : lpNorm (R-D) 2 μ ≤ B := (lpNorm_mono_real (memLp_const B) hbd).trans_eq
    (by simp [Real.norm_eq_abs,abs_of_nonneg hB])
  change lpNorm R 2 μ ≤ lpNorm D 2 μ + B
  calc
    _ = lpNorm ((R-D)+D) 2 μ := by rw [sub_add_cancel]
    _ ≤ lpNorm (R-D) 2 μ + lpNorm D 2 μ := lpNorm_add_le hmem (by norm_num)
    _ ≤ _ := by linarith

private theorem residual_tendsto_at_pair (M : Model d) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (h : Tendsto (fun n => lpNorm (fun ω => integratedRecordResidual M H n ω t f)
      2 (runLaw M.toSamplerData n)) atTop (𝓝 0)) :
    Tendsto (fun n => lpNorm (fun ω => recordComparisonResidual M n ω t f)
      2 (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  have hroot : Tendsto (fun n => Real.sqrt (population n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h.add (hroot.const_div_atTop (2*C))) (fun _ => lpNorm_nonneg)
    (fun n => lpNorm_recordComparisonResidual_le_integrated M n ht hf hb)

/-- G4.60–63 discharge G2T.57 at a specified terminal pair. For each fixed
depth a bound uniform over the simplex and the row suffices for dominated
convergence. The integrated drift limit is needed at each deterministic tuple. -/
theorem recordResidualLimits_of_integrated (M : Model d) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hfixed : Tendsto (fun n => lpNorm (fun ω => integratedRecordResidual M H n ω t f) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0))
    (hdiag : ∀ (k : ℕ) (u : Fin (k+1) → ℝ), u ∈ timeSimplex (k+1) 0 t →
      Tendsto (fun n => lpNorm (fun ω => integratedRecordResidual M H n ω (u 0)
        (orderedResponse M u f)) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0))
    (hbound : ∀ k : ℕ, ∃ B : ℝ, ∀ (n : ℕ) (u : Fin (k+1) → ℝ), u ∈ timeSimplex (k+1) 0 t →
      lpNorm (fun ω => integratedRecordResidual M H n ω (u 0) (orderedResponse M u f))
        2 (runLaw M.toSamplerData n) ≤ B) :
    RecordResidualLimits M t f := by
  refine ⟨residual_tendsto_at_pair M ht hf hb hfixed, ?_⟩
  intro k
  let U := timeSimplex (k+1) 0 t
  let μ := runLaw M.toSamplerData
  let R (n : ℕ) (u : Fin (k+1) → ℝ) := lpNorm (fun ω =>
    recordComparisonResidual M n ω (u 0) (orderedResponse M u f)) 2 (μ n)
  have htime {u} (hu : u ∈ U) : u 0 ∈ Icc 0 H := ⟨(hu.2 0).1.le, (hu.2 0).2.le.trans ht.2⟩
  obtain ⟨m,hm⟩ := M.minimum_zero
  have hg (u : U) : Measurable (orderedResponse M u.val f) := by
    have h := measurable_orderedResponse_of_angular M hm (fun a g _ _ => M.tau_eq_massAngularTrace hm a g)
      (u := fun a : U => a.val) (fun i => (measurable_pi_apply i).comp measurable_subtype_coe)
      (fun a i => (a.2.2 i).1) hf hb
    exact h.comp ((measurable_const (a := u)).prodMk measurable_id)
  let A := 2^(k+1)*C
  have bg (u : U) : ∀ x, |orderedResponse M u.val f x| ≤ A :=
    abs_orderedResponse_le_of_surface_unit M (surface_unit_of_model M) le_rfl u.property hb
  obtain ⟨B,hB⟩ := hbound k
  have hU := measurableSet_timeSimplex (k+1) 0 t
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr
    (timeSimplex_volume_lt_top _ _ _).ne
  have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict U)
    (F := R) (f := fun _ => (0 : ℝ)) (fun _ => B + 2*A) (fun n => ?_) (integrable_const _)
    (fun n => ?_) ?_
  · simpa [U,R,μ] using h
  · have hmR := (ordered_recordComparisonResidual_regular M n (k+1) ht hf hb).1
    exact (aemeasurable_restrict_of_measurable_subtype hU
      (measurable_lpNorm_two_section (μ n) (fun (u : U) ω =>
        recordComparisonResidual M n ω (u.val 0) (orderedResponse M u.val f)) hmR)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) hU] with u hu
    rw [Real.norm_of_nonneg lpNorm_nonneg]
    have hroot : 1 ≤ Real.sqrt (population n) := by
      apply Real.one_le_sqrt.mpr
      unfold population
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hA : 0 ≤ A := by have := (abs_nonneg _).trans (hb 0); dsimp [A]; positivity
    exact (lpNorm_recordComparisonResidual_le_integrated M n (htime hu) (hg ⟨u,hu⟩) (bg ⟨u,hu⟩)).trans
      (add_le_add (hB n u hu) (div_le_self (by positivity) hroot))
  · filter_upwards [ae_restrict_mem (μ := volume) hU] with u hu
    exact residual_tendsto_at_pair M (htime hu) (hg ⟨u,hu⟩) (bg ⟨u,hu⟩) (hdiag k u hu)

end NestedSampling
