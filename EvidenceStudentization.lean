module

public import EvidenceInitialVarianceEstimator
public import Solution
public import EvidenceResponseVariance
public import CompletedEvidenceLLN
import Mathlib.Analysis.Calculus.DSlope

/-! # Scalar evidence inference with auxiliary variance sampling -/

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory Filter
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ}

/-- Project the common continuous path law at the exact terminal horizon,
including the final partial mesh cell. -/
theorem completedEvidence_terminal_clt (M : Model d) (F : Tests M m l) {H : ℝ} (hH : 0 ≤ H) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (total M.toSamplerData n ω (completed n H) - M.evidence)) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 (limitCov M F H .evidence H .evidence).toNNReal) := by
  obtain ⟨_, _, _, _, ⟨ν,hg,_,hp,_⟩,_⟩ := generalJointCLT M F H hH
  obtain ⟨W,V,hW,hV,_,_,hw⟩ := hp
  let u : ClockInterval H := ⟨H,hH,le_rfl⟩
  have h := hw.continuous_comp (g := fun w => w u .evidence)
    ((continuous_apply _).comp (continuous_eval_const _))
  have h' : TendstoInDistribution (fun n ω => fluctuation M F n ω H .evidence)
      atTop (fun w => w u .evidence) (runLaw M.toSamplerData) ν.toMeasure := by
    apply h.congr
    · intro n
      filter_upwards [hW n] with ω hω
      change W n ω u .evidence = _
      rw [hω u]
      simp [polygon, u]
    · filter_upwards [hV] with w hw'
      change V w u .evidence = _
      rw [hw' u]
      simp [pathValue, u, hH]
  have he : ν.toMeasure.map (fun w => w u .evidence) =
      gaussianReal 0 (limitCov M F H .evidence H .evidence).toNNReal := by
    simpa [u] using (hg.2 1 (fun _ => u) (fun _ => .evidence) (fun _ => 1)).2
  refine ⟨h'.forall_aemeasurable, aemeasurable_id, ?_⟩
  convert! h'.tendsto using 2
  simp [he]

variable {A : ℕ → Type*} [∀ n, MeasurableSpace (A n)]
  (ρ : (n : ℕ) → Measure (A n)) [∀ n, IsProbabilityMeasure (ρ n)]

/-- The auxiliary draws may have arbitrary row-dependent distributions. -/
theorem completedEvidence_aux_clt (M : Model d) (F : Tests M m l) {H : ℝ} (hH : 0 ≤ H) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (total M.toSamplerData n ω.1 (completed n H) - M.evidence)) atTop id
      (fun n => (runLaw M.toSamplerData n).prod (ρ n))
      (gaussianReal 0 (limitCov M F H .evidence H .evidence).toNNReal) := by
  have h := completedEvidence_terminal_clt M F hH
  have hrow (n : ℕ) : HasLaw Prod.fst (runLaw M.toSamplerData n)
      ((runLaw M.toSamplerData n).prod (ρ n)) := measurePreserving_fst.hasLaw
  have hh (n : ℕ) := (hasLaw_map (h.forall_aemeasurable n)).fun_comp (hrow n)
  refine ⟨fun n => (hh n).aemeasurable, aemeasurable_id, h.tendsto.congr fun n => ?_⟩
  exact Subtype.ext (hh n).map_eq.symm

/-- The studentization implication in C1 (5) for completed deletion weights,
given consistency of a measurable estimate on the run-plus-auxiliary law. -/
theorem completedEvidence_studentized_clt (M : Model d) (F : Tests M m l) {H : ℝ} (hH : 0 ≤ H)
    (V : (n : ℕ) → Noise M.toSamplerData n × A n → ℝ) (hm : ∀ n, Measurable (V n))
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ((runLaw M.toSamplerData n).prod (ρ n))
      {ω | ε ≤ |V n ω - limitCov M F H .evidence H .evidence|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (total M.toSamplerData n ω.1 (completed n H) - M.evidence) / Real.sqrt (V n ω)) atTop id
      (fun n => (runLaw M.toSamplerData n).prod (ρ n)) (gaussianReal 0 1) :=
  studentized_gaussian_rows (limitCov_evidence_pos M F hH) (completedEvidence_aux_clt ρ M F hH) hm hc

/-- The logarithm divided difference, extended on the diagonal by its derivative,
is measurable for every fixed centre. -/
theorem measurable_logSlope (z : ℝ) : Measurable (dslope Real.log z) := by
  have he : dslope Real.log z = fun x =>
      if x = z then deriv Real.log z else (x - z)⁻¹ * (Real.log x - Real.log z) := by
    funext x
    split
    · subst x
      exact dslope_same _ _
    · rename_i h
      rw [dslope_of_ne _ h, slope_def_field, div_eq_inv_mul]
  rw [he]
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    ((measurable_id.sub_const _).inv.mul (Real.measurable_log.sub_const _))

private theorem completedEvidence_aux_transform (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {g : ℝ → ℝ} (hg : ContinuousAt g M.evidence) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => ((runLaw M.toSamplerData n).prod (ρ n))
      {ω | ε ≤ |g (total M.toSamplerData n ω.1 (completed n H)) - g M.evidence|}) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hg ε hε
  have h := completedEvidence_randomIndex_lln M hH (fun n _ => completed n H)
    (fun _ _ => le_rfl) hδ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
  intro n
  have hrow : MeasurePreserving Prod.fst ((runLaw M.toSamplerData n).prod (ρ n))
      (runLaw M.toSamplerData n) := measurePreserving_fst
  have hm : MeasurableSet {ω | δ ≤ |total M.toSamplerData n ω (completed n H) - M.evidence|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((measurable_total M.toSamplerData n (completed n H)).sub_const M.evidence))
  dsimp only
  rw [← hrow.measure_preimage hm.nullMeasurableSet]
  apply measure_mono
  intro ω hω
  contrapose! hω
  simp only [mem_preimage, mem_ofPred_eq, not_le] at hω ⊢
  rw [← Real.dist_eq] at hω ⊢
  exact hd hω

/-- C1 (78). The derivative of the logarithm scales the limiting variance. -/
theorem completedLogEvidence_aux_clt (M : Model d) (F : Tests M m l) {H : ℝ} (hH : 0 ≤ H) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (Real.log (total M.toSamplerData n ω.1 (completed n H)) - Real.log M.evidence)) atTop id
      (fun n => (runLaw M.toSamplerData n).prod (ρ n))
      (gaussianReal 0 ((limitCov M F H .evidence H .evidence) / M.evidence ^ 2).toNNReal) := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hg : ContinuousAt (dslope Real.log M.evidence) M.evidence :=
    continuousAt_dslope_same.mpr (Real.differentiableAt_log hz.ne')
  let v := limitCov M F H .evidence H .evidence
  have h := continuous_comp_slutsky_rows (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop)
    (completedEvidence_aux_clt ρ M F hH)
    (fun n => (measurable_logSlope M.evidence).comp
      ((measurable_total M.toSamplerData n (completed n H)).comp measurable_fst))
    (completedEvidence_aux_transform ρ M hH hg)
  have h' : TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (Real.log (total M.toSamplerData n ω.1 (completed n H)) - Real.log M.evidence))
      atTop (fun x => x / M.evidence) (fun n => (runLaw M.toSamplerData n).prod (ρ n))
      (gaussianReal 0 v.toNNReal) := by
    apply h.congr
    · intro n
      apply ae_of_all
      intro ω
      dsimp
      rw [mul_assoc]
      exact congrArg (fun z => Real.sqrt (population n) * z)
        (sub_smul_dslope Real.log M.evidence _)
    · apply ae_of_all
      intro ω
      simp [Real.deriv_log, div_eq_mul_inv]
  refine ⟨h'.forall_aemeasurable, aemeasurable_id, ?_⟩
  convert! h'.tendsto using 2
  have hs : NNReal.mk (M.evidence ^ 2) (sq_nonneg _) = (M.evidence ^ 2).toNNReal :=
    Subtype.ext (by simp [Real.toNNReal_of_nonneg (sq_nonneg _)])
  simp [gaussianReal_map_div_const, hs, Real.toNNReal_div' (sq_nonneg _), v]

/-- Given consistent variance estimates, the C1 (79) log-evidence pivot uses
the observed total in its numerator. -/
theorem completedLogEvidence_studentized_clt (M : Model d) (F : Tests M m l) {H : ℝ} (hH : 0 ≤ H)
    (V : (n : ℕ) → Noise M.toSamplerData n × A n → ℝ) (hm : ∀ n, Measurable (V n))
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ((runLaw M.toSamplerData n).prod (ρ n))
      {ω | ε ≤ |V n ω - limitCov M F H .evidence H .evidence|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      total M.toSamplerData n ω.1 (completed n H) *
      (Real.log (total M.toSamplerData n ω.1 (completed n H)) - Real.log M.evidence) /
      Real.sqrt (V n ω)) atTop id (fun n => (runLaw M.toSamplerData n).prod (ρ n))
      (gaussianReal 0 1) := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  let g := fun x => x * dslope Real.log M.evidence x
  have hg : ContinuousAt g M.evidence :=
    continuousAt_id.mul (continuousAt_dslope_same.mpr (Real.differentiableAt_log hz.ne'))
  have hm' : Measurable g := measurable_id.mul (measurable_logSlope _)
  have h := continuous_comp_slutsky_rows (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop)
    (completedEvidence_studentized_clt ρ M F hH V hm hc)
    (fun n => hm'.comp ((measurable_total M.toSamplerData n (completed n H)).comp measurable_fst))
    (completedEvidence_aux_transform ρ M hH hg)
  apply h.congr
  · intro n
    apply ae_of_all
    intro ω
    dsimp [g]
    rw [show ∀ y : ℝ, Real.log y - Real.log M.evidence =
      (y - M.evidence) * dslope Real.log M.evidence y from
        fun y => (sub_smul_dslope Real.log M.evidence y).symm]
    ring
  · apply ae_of_all
    intro ω
    simp [g, Real.deriv_log, hz.ne']

end NestedSampling
