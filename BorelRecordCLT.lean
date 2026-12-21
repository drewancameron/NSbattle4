module

public import BorelDriftLimit

/-! # Fixed bounded Borel record coordinates (G4.60–63 and G2T.57–59) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace NestedSampling
variable {d : ℕ}

/-- Each ordered tuple is fixed before the local limit is invoked. Its exceptional
set of integration times may depend on both the tuple and the terminal test. -/
theorem recordResidualLimits_of_borel (M : Model d) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {g : Point d → ℝ} (hg : Measurable g) {C : ℝ} (bg : ∀ x, |g x| ≤ C) : RecordResidualLimits M t g := by
  apply recordResidualLimits_of_local_on_tuples M ht hg bg
  · exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) (localDriftConvergence_of_borel M H hg bg)
  · intro k u hu
    obtain ⟨x,hx⟩ := M.minimum_zero
    have h := measurable_orderedResponse_of_angular M hx (fun a f _ _ => M.tau_eq_massAngularTrace hx a f)
      (u := fun _ : Unit => u) (fun _ => measurable_const) (fun _ i => (hu.2 i).1) hg bg
    have hm : Measurable (orderedResponse M u g) :=
      h.comp ((measurable_const (a := ())).prodMk measurable_id)
    have hb := abs_orderedResponse_le_of_surface_unit M (surface_unit_of_model M) le_rfl hu bg
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ((hu.2 0).2.le.trans ht.2))
      (localDriftConvergence_of_borel M H hm hb)

/-- Joint centered records at separate deterministic times, with arbitrary repetitions. -/
theorem centeredRecord_vector_clt_of_borel (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {p : ℕ} (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => centeredRecord M n ω (t i) (f i)))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (xiCovMatrix M t f)) :=
  centeredRecord_vector_clt_of_residualLimits M hH t f hf bf fun i =>
    recordResidualLimits_of_borel M (t i).2 (hf i) (bf i).choose_spec

end NestedSampling
