module

public import ParticleMeshRankLaw
public import ParticleMeshCubeLaw

/-! # Identification by finite integrals

The input to each integral is a probability on a finite cube specified by
all its polynomial moments. Only the Laplace exponent at nonnegative integers
enters the specification. The grid in the powered rank has width 1/(j+1)
and spans [0,j+1]. The sequence of integrals determines the rank law. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d m : ℕ} (M : Model d) {x : Point d} {u p h : ℝ}

def MeshGridMoments (x : Point d) (p h : ℝ)
    (ν : ProbabilityMeasure (Fin m → Set.Icc (0:ℝ) 1)) : Prop :=
  ∀ k : Fin m → ℕ, (∫ y : Fin m → Set.Icc (0:ℝ) 1,
    ∏ i, (((y i).val : ℂ) ^ k i) ∂(ν : Measure _)) = meshGridTransform M x p h k

theorem meshGridMoments_exists (hx : M.V x = 0) (hp : 0 < p) (hh : 0 < h) (m : ℕ) :
    ∃ ν : ProbabilityMeasure (Fin m → Set.Icc (0:ℝ) 1), MeshGridMoments M x p h ν := by
  obtain ⟨ν,hm,_⟩ := mesh_cube_law M.toSamplerData (meshCube M p h m 1)
    (meshCube_measurable M p h m 1) (meshGridTransform M x p h) (meshCube_limit M hx hp hh 1)
  exact ⟨ν,hm⟩

theorem meshGridMoments_integral (hx : M.V x = 0) (hp : 0 < p) (hh : 0 < h)
    (u : ℝ) {ν : ProbabilityMeasure (Fin m → Set.Icc (0:ℝ) 1)}
    (hν : MeshGridMoments M x p h ν) (f : (Fin m → Set.Icc (0:ℝ) 1) → ℂ)
    (hf : Continuous f) :
    Tendsto (fun n => ∫ ω, f (meshCube M p h m u n ω) ∂runLaw M.toSamplerData n)
      atTop (𝓝 (∫ y, f y ∂(ν : Measure _))) := by
  obtain ⟨μ,hm,hμ⟩ := mesh_cube_law M.toSamplerData (meshCube M p h m u)
    (meshCube_measurable M p h m u) (meshGridTransform M x p h) (meshCube_limit M hx hp hh u)
  rw [mesh_cube_unique ν μ (fun k => (hν k).trans (hm k).symm) f hf]
  exact hμ f hf

/-- The limiting characteristic function uses any choice of finite cube
laws with the given moments. The right-hand side of each moment equation
uses only the cells and the peak holding probabilities. -/
theorem meshRankLaw_charFun (hx : M.V x = 0) (hu : 0 < u) (hp : 0 < p)
    {ν : ∀ j : ℕ, ProbabilityMeasure (Fin (meshSize j) → Set.Icc (0:ℝ) 1)}
    (hν : ∀ j, MeshGridMoments M x p (meshWidth j) (ν j)) (r : ℝ) :
    Tendsto (fun j => ∫ y, meshPhase r (meshCubeGrid p (meshWidth j) (meshSize j) u y)
      ∂(ν j : Measure _)) atTop (𝓝 (charFun (meshRankLaw M hu hp : Measure ℝ) r)) := by
  let Z := fun j n => ∫ ω, meshPhase r (meshGridValue M p (meshWidth j) (meshSize j) u n ω)
    ∂runLaw M.toSamplerData n
  let X := fun n => ∫ ω, meshPhase r (meshMoment M p n ω (meshIndex u n)) ∂runLaw M.toSamplerData n
  have hZ (j) : Tendsto (Z j) atTop
      (𝓝 (∫ y, meshPhase r (meshCubeGrid p (meshWidth j) (meshSize j) u y) ∂(ν j : Measure _))) := by
    unfold Z
    simp_rw [meshGridValue_eq M p (meshWidth j) (meshSize j) hu]
    exact meshGridMoments_integral M hx hp (meshWidth_pos j) u (hν j)
      (meshPhase r ∘ meshCubeGrid p (meshWidth j) (meshSize j) u)
      ((show Continuous (meshPhase r) by unfold meshPhase; fun_prop).comp
        (meshCubeGrid_continuous ..))
  have close (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ j in atTop, ∀ᶠ n in atTop, dist (X n) (Z j n) ≤ ε := by
    have hv : 0 < |r|+2 := by positivity
    have hd := div_pos he hv
    filter_upwards [meshMoment_riemann M hu hp hd hd] with j hj
    filter_upwards [hj] with n hn
    have h' := meshPhase_integral_sub_le (μ := runLaw M.toSamplerData n)
      (meshMoment_measurable M p n (meshIndex u n))
      (meshGridValue_measurable M p (meshWidth j) (meshSize j) hu n)
      (W := fun _ => 1) measurable_const (fun _ => (norm_one (α := ℂ)).le) r hd hn
    simp only [mul_one] at h'
    rw [dist_eq_norm]
    exact h'.trans_eq (by rw [← add_mul,mul_div_cancel₀ _ hv.ne'])
  obtain ⟨c,hc,hlim⟩ := late_limits hZ close
  rw [← tendsto_nhds_unique hc (meshMoment_char M hu hp r)]
  exact hlim

end ParticleReview.Shrinking
