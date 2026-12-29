module

public import ParticleMeshEndpoint
public import ParticleMeshMomentHit
public import ParticleMeshIdentification

/-! # Population mesh laws on the original Gaussian row

Use `mesh_time_exact` for a tolerance of ρ/N and `mesh_time_law` whenever
N times the tolerance tends to ρ > 0. The rank moment law in these
statements is determined by the finite integrals in `meshRankLaw_iff`.
`mesh_hit_joint` gives independence in the limit at the actual strict hit.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d} {p u ρ : ℝ} {δ : ℕ → ℝ}

/-- A characterization using only the deterministic cells, peak holding
probabilities and finite cube laws. Each allowed choice gives the same limit. -/
theorem meshRankLaw_iff (hx : M.V x = 0) (hu : 0 < u) (hp : 0 < p)
    (μ : ProbabilityMeasure ℝ) :
    μ = meshRankLaw M hu hp ↔
    ∃ ν : ∀ j : ℕ, ProbabilityMeasure (Fin (meshSize j) → Set.Icc (0:ℝ) 1),
      (∀ j, MeshGridMoments M x p (meshWidth j) (ν j)) ∧
      ∀ r : ℝ, Tendsto (fun j =>
        ∫ y, meshPhase r (meshCubeGrid p (meshWidth j) (meshSize j) u y) ∂(ν j : Measure _))
          atTop (𝓝 (charFun (μ : Measure ℝ) r)) := by
  constructor
  · rintro rfl
    choose ν hν using fun j => meshGridMoments_exists M hx hp (meshWidth_pos j) (meshSize j)
    exact ⟨ν,hν,meshRankLaw_charFun M hx hu hp hν⟩
  rintro ⟨ν,hν,h⟩
  apply Subtype.ext
  change (μ : Measure ℝ) = (meshRankLaw M hu hp : Measure ℝ)
  exact Measure.ext_of_charFun (funext fun r =>
    tendsto_nhds_unique (h r) (meshRankLaw_charFun M hx hu hp hν r))

/-- Every positive power is allowed. Both random coordinates are taken
after the same strict stopping event. -/
theorem mesh_hit_joint (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) (hp : 0 < p) :
    TendstoInDistribution (fun n ω =>
      (meshMoment M p n ω (stopIndex M.toSamplerData n ω (δ n)),
        Real.sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence))) atTop id
      (runLaw M.toSamplerData)
      ((meshRankLaw M (meshMass_pos M hr) hp : Measure ℝ).prod
        (gaussianReal 0 (lateVariance M).toNNReal)) :=
  mesh_moment_hit_joint M hδ hr hρ hp _
    (meshMoment_joint M (meshMass_pos M hr) hp hδ (mesh_tolerance_zero hρ))

/-- The endpoint law with a supplied peak and an internally chosen fluid crossing. -/
theorem mesh_endpoint (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) (hdim : 4*M.b ≤ (d:ℝ)) :
    ∃ t : ℕ → ℝ,
      (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) ∧
      TendstoInDistribution (fun n ω => (population n)^(peakExponent M) *
        (t n - firstHitTime M (δ n) n ω)) atTop id (runLaw M.toSamplerData)
          (meshEndpointLaw M x hr : Measure ℝ) := by
  obtain ⟨t,ht,_⟩ := gaussian_stopping M hδ (mesh_tolerance_zero hρ)
  exact ⟨t,ht,mesh_time_law M hx hδ hr hρ ht hdim⟩

end ParticleReview.Shrinking
