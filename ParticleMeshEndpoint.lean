module

public import ParticleMeshRankLaw
public import ParticleMeshTimeLaw
public import ParticleMeshTime

/-! # Distribution of the first strict physical hit at the population mesh

Keep the exact deterministic fluid crossing. The independent Gaussian
contribution is present at d = 4b. Above this dimension only the rank
moment contributes. All ties remain on the original Gaussian row. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d} {δ t : ℕ → ℝ} {ρ : ℝ}

theorem meshMass_pos (hr : 0 < ρ) : 0 < ρ * M.evidence :=
  mul_pos hr ((remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl)

/-- Limit of the time error, with the sign fluid time minus observed time. -/
def meshEndpointLaw (x : Point d) (hr : 0 < ρ) : ProbabilityMeasure ℝ :=
  meshTimeLaw M x ρ (meshRankLaw M (meshMass_pos M hr) (peakExponent_pos M))

theorem mesh_time_law (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hdim : 4*M.b ≤ (d:ℝ)) :
    TendstoInDistribution (fun n ω => (population n)^(peakExponent M) *
      (t n - firstHitTime M (δ n) n ω)) atTop id (runLaw M.toSamplerData)
        (meshEndpointLaw M x hr : Measure ℝ) :=
  mesh_time_law_of_joint M hx hδ hr hρ ht hdim _
    (meshMoment_joint M (meshMass_pos M hr) (peakExponent_pos M) hδ (mesh_tolerance_zero hρ))

theorem mesh_time_exact (hx : M.V x = 0) (hr : 0 < ρ)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = ρ / population n * deadCentre M (t n))
    (hdim : 4*M.b ≤ (d:ℝ)) :
    TendstoInDistribution (fun n ω => (population n)^(peakExponent M) *
      (t n - firstHitTime M (ρ / population n) n ω)) atTop id (runLaw M.toSamplerData)
        (meshEndpointLaw M x hr : Measure ℝ) := by
  have hn (n) : 0 < population n := by unfold population; positivity
  exact mesh_time_law M hx (δ := fun n => ρ / population n)
    (fun n => div_pos hr (hn n)) hr
    (tendsto_const_nhds.congr fun n => (mul_div_cancel₀ ρ (hn n).ne').symm) ht hdim

end ParticleReview.Shrinking
