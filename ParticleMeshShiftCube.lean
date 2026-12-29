module

public import ParticleMeshShiftGrid
public import ParticleMeshIdentification
import all InitialBirthCLT
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # The shifted grids have the same iterated limit

At a fixed grid, the cube law is specified by its monomials. The shift
does not change those limiting moments. After the row limit, the grid
laws therefore approach the same rank law as at shift zero. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
open scoped BoundedContinuousFunction
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d} {p u l : ℝ}

theorem meshShiftCube_law (hx : M.V x = 0) (hp : 0 < p) (u : ℝ) (hl : 0 ≤ l) (j : ℕ) :
    ∃ ν : ProbabilityMeasure (Fin (meshSize j) → Set.Icc (0:ℝ) 1),
      MeshGridMoments M x p (meshWidth j) ν ∧
      ∀ g : (Fin (meshSize j) → Set.Icc (0:ℝ) 1) → ℝ, Continuous g →
        Tendsto (fun n => ∫ ω, g (meshShiftCube M p u l j n ω) ∂runLaw M.toSamplerData n)
          atTop (𝓝 (∫ y, g y ∂(ν : Measure _))) := by
  obtain ⟨ν,hν,hf⟩ := mesh_cube_law M.toSamplerData (meshShiftCube M p u l j)
    (meshShiftCube_measurable M p u l j) (meshGridTransform M x p (meshWidth j))
    (meshShiftCube_limit M hx hp u hl j)
  refine ⟨ν,hν,fun g hg => ?_⟩
  have h := hf (fun y => (g y : ℂ)) (Complex.continuous_ofReal.comp hg)
  simp only [integral_complex_ofReal] at h
  simpa only [Function.comp_def,Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp h

/-- Any choice of finite cube laws with the specified moments gives
the same weak limit after applying the powered-rank grid. -/
theorem meshCubeGrid_weak (hx : M.V x = 0) (hu : 0 < u) (hp : 0 < p)
    {ν : ∀ j : ℕ, ProbabilityMeasure (Fin (meshSize j) → Set.Icc (0:ℝ) 1)}
    (hν : ∀ j, MeshGridMoments M x p (meshWidth j) (ν j)) :
    Tendsto (fun j => (ν j).map (meshCubeGrid p (meshWidth j) (meshSize j) u))
      atTop (𝓝 (meshRankLaw M hu hp)) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro r
  refine (meshRankLaw_charFun M hx hu hp hν r).congr fun j => ?_
  exact (charFun_row (meshCubeGrid_continuous p (meshWidth j) (meshSize j) u).measurable.aemeasurable
    r).symm

/-- Fix a nonnegative shift before either limit. The population tends
to infinity first at each fixed grid, then the grid is refined. -/
theorem meshShiftGrid_limit (hx : M.V x = 0) (hu : 0 < u) (hp : 0 < p) (hl : 0 ≤ l)
    (f : ℝ →ᵇ ℝ) :
    ∃ b : ℕ → ℝ, (∀ j, Tendsto (fun n => ∫ ω, f (meshShiftGrid M p u l j n ω)
      ∂runLaw M.toSamplerData n) atTop (𝓝 (b j))) ∧
      Tendsto b atTop (𝓝 (∫ y, f y ∂(meshRankLaw M hu hp : Measure ℝ))) := by
  choose ν hν hf using meshShiftCube_law M hx hp u hl
  let G j := meshCubeGrid p (meshWidth j) (meshSize j) u
  have hg (j) : Continuous (G j) := meshCubeGrid_continuous ..
  refine ⟨fun j => ∫ y, f (G j y) ∂(ν j : Measure _),fun j => ?_,?_⟩
  · simp_rw [meshShiftGrid_eq M p hu]
    exact hf j (f ∘ G j) (f.continuous.comp (hg j))
  · have h := meshCubeGrid_weak M hx hu hp hν
    refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h f).congr fun j => ?_
    exact integral_map (hg j).measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable

end ParticleReview.Shrinking
