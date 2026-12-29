module

public import ParticleTimeAboveFit
public import ParticleTimeBracketClose
public import ParticleTimeUniformInterval
public import ParticleTimeCubeFit

/-! # Time inference across the population mesh

For the Gaussian walk at the first strict hit, the fitted law approximates
every strict upper tail simultaneously. Coverage targets the exact
positive fluid crossing. The additional lower bound on the mesh ratio
is used only for comparison with the actual bias and variance.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Filter Set Topology
namespace ParticleReview.Shrinking
open TimeClosure
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}
  (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
  (hdim : 4*M.b ≤ (d:ℝ))

include hδ hd ht hdim

/-- The fitted law tracks the changing distribution of the signed error.
The existential threshold is inside the outer probability. -/
theorem mesh_time_moving_all (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ y : ℝ,
      ε ≤ |(meshFitLaw M (parameter M δ n ω) : Measure ℝ).real (Ioi y) -
        (runLaw M.toSamplerData n).real {w |
          y < (population n)^peakExponent M * (t n - firstHitTime M (δ n) n w)}|})
      atTop (𝓝 0) :=
  moving_law M δ t ⟨hδ,hd,ht,hdim⟩ ε he

/-- Retain the finite-row Gaussian coefficient even when it tends to zero. -/
theorem mesh_time_upper_all :
    TendstoInDistribution (TimeClosure.upper M δ t) atTop id
      (runLaw M.toSamplerData) unitDraw :=
  all_rates M δ t ⟨hδ,hd,ht,hdim⟩

/-- Both endpoints of the probability interval may lie on the boundary. -/
theorem mesh_time_coverage_all {α β : ℝ} (hα : 0 ≤ α) (hle : α ≤ β) (hβ : β ≤ 1) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real
      {ω | TimeClosure.upper M δ t n ω ∈ Icc α β}) atTop (𝓝 (β - α)) :=
  coverage M ⟨hδ,hd,ht,hdim⟩ hα hle hβ

/-- Interior probability thresholds give finite measurable interval endpoints
on every row and asymptotic coverage of the exact crossing. -/
theorem mesh_time_interval_all {α β : ℝ} (hα : 0 < α) (hle : α ≤ β) (hβ : β < 1) :
    ∃ l r : ∀ n, Noise M.toSamplerData n → ℝ,
      (∀ n, Measurable (l n) ∧ Measurable (r n) ∧ ∀ ω, l n ω ≤ r n ω ∧
        {s : ℝ | TimeClosure.upper M δ (fun _ => s) n ω ∈ Icc α β} = Icc (l n ω) (r n ω)) ∧
      Tendsto (fun n => (runLaw M.toSamplerData n).real
        {ω | t n ∈ Icc (l n ω) (r n ω)}) atTop (𝓝 (β - α)) :=
  interval_coverage M ⟨hδ,hd,ht,hdim⟩ hα hle hβ

/-- The existing bias and variance fits also work on unbounded ratios
provided the ratios eventually stay above a positive lower bound. -/
theorem mesh_time_fit_above {a : ℝ} (ha : 0 < a)
    (hl : ∀ᶠ n in atTop, a ≤ population n * δ n) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ aboveError M δ t n ω}) atTop (𝓝 0) :=
  above_moments M δ t ⟨hδ,hd,ht,hdim⟩ a ha hl ε he

end ParticleReview.Shrinking
