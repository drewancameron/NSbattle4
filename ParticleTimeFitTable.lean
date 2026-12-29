module

public import ParticleTimeFitDiagonal
public import ParticleTimeFitRows

/-! # Reading the mesh rank law at a varying positive mass

Vary the tolerance on the actual row. Convergence along every sequence
of masses implies continuity of the table and uniform approximation on
each compact set of positive masses. The finite-row lookup may jump.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
open scoped BoundedContinuousFunction
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {p : ℝ}

private theorem time_rank_test (hp : 0 < p) (f : ℝ →ᵇ ℝ) (a : ℕ → Ioi (0:ℝ))
    (x : Ioi (0:ℝ)) (ha : Tendsto a atTop (𝓝 x)) :
    Tendsto (fun n => ∫ ω, f (timeRankSample M p n (a n) ω) ∂runLaw M.toSamplerData n)
      atTop (𝓝 (∫ t, f t ∂(meshRankLaw M x.property hp : Measure ℝ))) := by
  have h := time_rank_weak M hp a x ha
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).mp h f

/-- Weak continuity on the entire positive mass axis for each positive power. -/
theorem meshRankLaw_continuous (hp : 0 < p) :
    Continuous (fun u : Ioi (0:ℝ) => meshRankLaw M u.property hp) := by
  refine continuous_iff_continuousAt.mpr fun x =>
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
  exact (time_fit_continuous
    (fun n u => ∫ ω, f (timeRankSample M p n u ω) ∂runLaw M.toSamplerData n)
    (fun u => ∫ t, f t ∂(meshRankLaw M u.property hp : Measure ℝ))
    (time_rank_test M hp f)).tendsto x

theorem meshRankLaw_uniform (hp : 0 < p) (f : ℝ →ᵇ ℝ)
    (K : Set (Ioi (0:ℝ))) (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n u => ∫ ω, f (timeRankSample M p n u ω) ∂runLaw M.toSamplerData n)
      (fun u => ∫ t, f t ∂(meshRankLaw M u.property hp : Measure ℝ)) atTop K :=
  time_fit_uniform _ _ (time_rank_test M hp f) K hK

def timeRankTable (hp : 0 < p) (u : Ioi (0:ℝ)) : ℝ × ℝ × ℝ :=
  let Q := (meshRankLaw M u.property hp : Measure ℝ)
  (∫ t, t ∂Q, ∫ t, t^2 ∂Q, variance id Q)

def timeRankRowTable (p : ℝ) (n : ℕ) (u : Ioi (0:ℝ)) : ℝ × ℝ × ℝ :=
  let P := runLaw M.toSamplerData n
  let X := timeRankSample M p n u
  (∫ ω, X ω ∂P, ∫ ω, (X ω)^2 ∂P, variance X P)

private theorem time_rank_table (hp : 0 < p) (hp1 : p ≤ 1)
    (a : ℕ → Ioi (0:ℝ)) (x : Ioi (0:ℝ)) (ha : Tendsto a atTop (𝓝 x)) :
    Tendsto (fun n => timeRankRowTable M p n (a n)) atTop (𝓝 (timeRankTable M hp x)) := by
  obtain ⟨_,_,h₁,h₂,hv⟩ := time_rank_rows M hp hp1 a x ha
  exact h₁.prodMk_nhds (h₂.prodMk_nhds hv)

/-- Mean, second moment and actual variance use the same mass argument. -/
theorem timeRankTable_continuous (hp : 0 < p) (hp1 : p ≤ 1) :
    Continuous (timeRankTable M hp) :=
  time_fit_continuous (timeRankRowTable M p) _ (time_rank_table M hp hp1)

theorem timeRankTable_uniform (hp : 0 < p) (hp1 : p ≤ 1)
    (K : Set (Ioi (0:ℝ))) (hK : IsCompact K) :
    TendstoUniformlyOn (timeRankRowTable M p) (timeRankTable M hp) atTop K :=
  time_fit_uniform _ _ (time_rank_table M hp hp1) K hK

end ParticleReview.Shrinking
