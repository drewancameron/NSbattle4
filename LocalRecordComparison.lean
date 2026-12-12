module

public import ResidualTimeIntegral
public import GeneratorWordClosure

/-! # Fixed-time record comparison from the local G4 drift limit -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ}

/-- Local convergence needed for a single physical test integrated up to t.
The drift keeps the endpoint convention of the original horizon H. -/
def LocalDriftConvergenceOn (M : Model d) (H t : ℝ) (g : Point d → ℝ) : Prop :=
  ∀ᵐ s ∂volume.restrict (Ioo 0 t), Tendsto (fun n =>
    lpNorm (driftResidualIntegrand M H n g s) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0)

/-- Target-specific G2T.57. Each ordered test uses only the times below its own
first entry, and may have its own exceptional null set there. -/
theorem recordResidualLimits_of_local_on_tuples (M : Model d) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {g : Point d → ℝ} (hg : Measurable g) {C : ℝ} (bg : ∀ x, |g x| ≤ C)
    (hlocal : LocalDriftConvergenceOn M H t g)
    (htuples : ∀ (k : ℕ) (u : Fin (k+1) → ℝ), u ∈ timeSimplex (k+1) 0 t →
      LocalDriftConvergenceOn M H (u 0) (orderedResponse M u g)) : RecordResidualLimits M t g := by
  apply recordResidualLimits_of_integrated_pointwise M ht hg bg
  · exact (integratedRecordResidual_tendsto_of_local_on M ht hg bg hlocal).2
  · intro k u hu
    obtain ⟨x,hx⟩ := M.minimum_zero
    have h := measurable_orderedResponse_of_angular M hx (fun a f _ _ => M.tau_eq_massAngularTrace hx a f)
      (u := fun _ : Unit => u) (fun _ => measurable_const) (fun _ i => (hu.2 i).1) hg bg
    have hm : Measurable (orderedResponse M u g) := h.comp (measurable_const (a := ()) |>.prodMk measurable_id)
    have hb := abs_orderedResponse_le_of_surface_unit M (surface_unit_of_model M) le_rfl hu bg
    exact (integratedRecordResidual_tendsto_of_local_on M ⟨(hu.2 0).1.le,(hu.2 0).2.le.trans ht.2⟩
      hm hb (htuples k u hu)).2

/-- G2T.59 at one terminal pair, assuming local convergence only for that
target and its fixed ordered tests on their individual integration intervals. -/
theorem recordComparisonError_tendsto_of_local_on_tuples (M : Model d) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {g : Point d → ℝ} (hg : Measurable g) {C : ℝ} (bg : ∀ x, |g x| ≤ C)
    (hlocal : LocalDriftConvergenceOn M H t g)
    (htuples : ∀ (k : ℕ) (u : Fin (k+1) → ℝ), u ∈ timeSimplex (k+1) 0 t →
      LocalDriftConvergenceOn M H (u 0) (orderedResponse M u g)) :
    Tendsto (fun n => lpNorm (fun ω => recordComparisonError M n ω t g) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 0) :=
  recordComparisonError_tendsto_of_residualLimits M ht hg bg
    (recordResidualLimits_of_local_on_tuples M ht hg bg hlocal htuples)

/-- A single local convergence hypothesis on the physical test span supplies
the fixed-time residual and the integrated residual at each ordered depth.
The exceptional times in the hypothesis may depend on the deterministic test. -/
theorem recordResidualLimits_of_local_wordSpan (M : Model d) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {F : Fin l → Point d → ℝ} (hF : ∀ i, Measurable (F i))
    (bF : ∀ i, ∃ C : ℝ, ∀ x, |F i x| ≤ C) (i₁ : Fin l) (h₁ : F i₁ = fun _ => 1)
    (hlocal : ∀ g ∈ physicalWordSpan M F, LocalDriftConvergence M H g)
    {g : Point d → ℝ} (hg : g ∈ physicalWordSpan M F) : RecordResidualLimits M t g := by
  obtain ⟨hm,C,hb⟩ := physicalWordSpan_measurable_bound M hF bF hg
  apply recordResidualLimits_of_local_on_tuples M ht hm hb
  · exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) (hlocal g hg)
  · intro k u hu
    have hw := orderedResponse_mem_physicalWordSpan M hF bF i₁ h₁ u (fun i => (hu.2 i).1.le) hg
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ((hu.2 0).2.le.trans ht.2)) (hlocal _ hw)

/-- G2T.59 for every challenge record test, reduced to G4's local drift limit. -/
theorem recordComparisonError_tendsto_of_local_wordSpan (M : Model d) (F : Tests M m l)
    {H t : ℝ} (ht : t ∈ Icc 0 H)
    (hlocal : ∀ g ∈ physicalWordSpan M F.base, LocalDriftConvergence M H g) (i : Fin m) :
    Tendsto (fun n => lpNorm (fun ω => recordComparisonError M n ω t (F.record i)) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  have hm j := (F.continuous_base j).measurable
  obtain ⟨hg,C,hb⟩ := physicalWordSpan_measurable_bound M hm F.bounded_base (F.record_span i)
  exact recordComparisonError_tendsto_of_residualLimits M ht hg hb
    (recordResidualLimits_of_local_wordSpan M ht hm F.bounded_base F.oneIndex F.one_eq hlocal (F.record_span i))

/-- Joint Gaussian identification of the centred challenge record coordinates
at their separate deterministic terminal times from the same local condition. -/
theorem centeredRecord_vector_clt_of_local_wordSpan (M : Model d) (F : Tests M m l)
    {H : ℝ} (hH : 0 ≤ H) {p : ℕ} (t : Fin p → ClockInterval H) (i : Fin p → Fin m)
    (hlocal : ∀ g ∈ physicalWordSpan M F.base, LocalDriftConvergence M H g) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun j => centeredRecord M n ω (t j) (F.record (i j))))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (xiCovMatrix M t (fun j => F.record (i j)))) := by
  have hm j := (F.continuous_base j).measurable
  have hw j := physicalWordSpan_measurable_bound M hm F.bounded_base (F.record_span (i j))
  exact centeredRecord_vector_clt_of_residualLimits M hH t _ (fun j => (hw j).1) (fun j => (hw j).2)
    (fun j => recordResidualLimits_of_local_wordSpan M (t j).2 hm F.bounded_base F.oneIndex F.one_eq
      hlocal (F.record_span (i j)))

end NestedSampling
