module

public import ParticleTimeFitActual
public import ParticleTimeFitCompact
public import ParticleTimeFitCoverage

/-! # Inference on compact positive mesh ratios

The fitted pivot and comparisons with the actual bias and variance have
the same limits at every positive mesh ratio. They thus allow oscillating
ratios in any compact subinterval of the positive axis. The uncorrected
time itself may have different subsequential limits.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {a b : ℝ}
  (hδ : ∀ n, 0 < δ n)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
  (hdim : 4*M.b ≤ (d:ℝ))

include hδ ht hdim

/-- The scaled bias error tends to zero and the fitted variance divided
by the actual variance tends to one, in probability on the original rows. -/
theorem mesh_time_fit_compact (ha : 0 < a)
    (hab : ∀ᶠ n in atTop, population n * δ n ∈ Icc a b) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ meshTimeFitError M δ t n ω})
      atTop (𝓝 0) := by
  obtain ⟨x,hx⟩ := M.minimum_zero
  let F := fun n e v => runLaw M.toSamplerData n
    {ω | ε ≤ meshTimeFitError M (fun _ => e) (fun _ => v) n ω}
  exact time_fit_compact M F
    (fun _ _ hδ' ht' _ hr hρ => mesh_time_fit_actual M hx hδ' hr hρ ht' hdim ε he) hδ ht ha hab

/-- No limit for the mesh ratio or externally supplied minimizer is needed. -/
theorem mesh_time_upper_compact (ha : 0 < a)
    (hab : ∀ᶠ n in atTop, population n * δ n ∈ Icc a b) :
    TendstoInDistribution (meshTimeUpper M δ t) atTop id (runLaw M.toSamplerData) unitDraw := by
  obtain ⟨x,hx⟩ := M.minimum_zero
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n => (measurable_meshTimeUpper M hdim δ t n).aemeasurable) aemeasurable_id).mpr ?_
  intro f
  let F := fun n e v => ∫ ω, f (meshTimeUpper M (fun _ => e) (fun _ => v) n ω)
    ∂runLaw M.toSamplerData n
  refine time_fit_compact M F ?_ hδ ht ha hab
  intro D T hd ht' ρ hr hρ
  have h := mesh_time_upper M hx hd hr hρ ht' hdim
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).mp h f

/-- Inverting the fitted upper tail gives a confidence interval for the
exact crossing with asymptotic coverage β − α. -/
theorem mesh_time_coverage_compact (ha : 0 < a)
    (hab : ∀ᶠ n in atTop, population n * δ n ∈ Icc a b)
    {α β : ℝ} (hα : 0 ≤ α) (hle : α ≤ β) (hβ : β ≤ 1) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real
      {ω | meshTimeUpper M δ t n ω ∈ Icc α β}) atTop (𝓝 (β - α)) :=
  mesh_time_upper_coverage M hdim (mesh_time_upper_compact M hδ ht hdim ha hab) hα hle hβ

end ParticleReview.Shrinking
