module

public import ParticleTimeBracketLaw
public import ParticleTimeBracketLower
public import ParticleTimeBracketTail
public import ParticleTimeBracketTransfer

/-! # An explicit bracket for the rank tail at a single refinement

The unshifted strict cube tail is already a lower bound. The upper
bound keeps equality at the shifted threshold and pays the Laplace
budget only once. No coupling of the limiting laws is required.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Filter Set Topology
namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ} (M : Model d) {x : Point d} {p u l : ℝ}

/-- Each admissible finite cube bounds the strict rank tail at every
real argument. The Laplace test parameter is any positive real. -/
theorem cube_bracket (hx : M.V x = 0) (hp : 0 < p) (hp1 : p ≤ 1) (hu : 0 < u)
    (hl : 0 < l) {j : ℕ} {ν : ProbabilityMeasure (Fin (meshSize j) → Icc (0:ℝ) 1)}
    (hν : MeshGridMoments M x p (meshWidth j) ν) (y : ℝ) :
    let B := meshCubeGrid p (meshWidth j) (meshSize j) u
    let Q := (meshRankLaw M hu hp : Measure ℝ)
    (ν : Measure _).real {z | y < B z} ≤ Q.real (Ioi y) ∧
    Q.real (Ioi y) ≤ (ν : Measure _).real {z | y - meshWidth j ≤ B z} + budget M x p u l j := by
  intro B Q
  have hw : TendstoInDistribution (fun n ω => meshMoment M p n ω (meshIndex u n))
      atTop id (runLaw M.toSamplerData) Q := by
    refine ⟨fun n => (meshMoment_measurable M p n _).aemeasurable,aemeasurable_id,?_⟩
    simp only [Measure.map_id]
    exact meshMoment_weak M hu hp
  exact tail_bracket hw (rowGrid_weak M hx hp hu hν) (meshRankLaw_atomless M hu hp hp1)
    (rowGrid_le M hp u j) (rowGrid_tail M hx hp hu hl j) y

end ParticleReview.Shrinking.TimeClosure
