module

public import ParticleTimeMatchTransfer
public import ParticleTimeSmallMatch
public import ParticleTimeUniformFinite
public import ParticleTimeHighMatch
public import ParticleTimeLargeRank
public import ParticleTimeRegimeCombine

/-! # An upper-tail pivot for every positive shrinking tolerance

For d ≥ 4b, a single statistic at the exact positive crossing works
across the population mesh. Only the proof
uses different deterministic scales along different subsequences.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Filter Set Topology
namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ} (M : Model d) {x : Point d} {δ t : ℕ → ℝ}

/-- To obtain one common limit, it suffices to prove it whenever the
fitted and sampling laws admit a common atomless limit after rescaling. -/
theorem of_matches (hx : M.V x = 0) {B : Type} [TopologicalSpace B]
    (F : ℕ → ℝ → ℝ → B) (b : B)
    (hf : ∀ D T, Regime M D T → Match M x D T →
      Tendsto (fun n => F n (D n) (T n)) atTop (𝓝 b))
    (h : Regime M δ t) : Tendsto (fun n => F n (δ n) (t n)) atTop (𝓝 b) := by
  refine all_schedules M F b ?_ h
  intro D T hr hcase
  apply hf D T hr
  rcases hcase with hb | ⟨ρ,hρ,hm⟩ | ⟨h0,hj⟩
  · exact match_large M hx (large_rank M x) hr hb
  · exact match_finite M hx hr hρ hm
  · exact match_small M hx (small_rank M x) hr h0 hj

/-- Simultaneous strict upper-tail approximation in outer probability,
allowing arbitrary oscillation of the mesh ratio. -/
theorem moving_law (δ t : ℕ → ℝ) : MovingLaw M δ t := by
  intro h ε he
  obtain ⟨x,hx⟩ := M.minimum_zero
  let F := fun n e v => runLaw M.toSamplerData n (miss M (fun _ => e) (fun _ => v) ε n)
  exact of_matches M hx F 0 (fun _ _ hr hm => match_moving M hx hr hm ε he) h

/-- The uniform pivot uses the original strict hit and the full
finite-row Gaussian coefficient. -/
theorem all_rates (δ t : ℕ → ℝ) : AllRates M δ t := by
  intro h
  obtain ⟨x,hx⟩ := M.minimum_zero
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n => (measurable_upper M δ t h.2.2.2 n).aemeasurable) aemeasurable_id).mpr ?_
  intro f
  let F := fun n e v => ∫ ω, f (upper M (fun _ => e) (fun _ => v) n ω)
    ∂runLaw M.toSamplerData n
  refine of_matches M hx F _ ?_ h
  intro D T hr hm
  have hw := match_upper M hx hr hm
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hw.forall_aemeasurable hw.aemeasurable_limit).mp hw f

end ParticleReview.Shrinking.TimeClosure
