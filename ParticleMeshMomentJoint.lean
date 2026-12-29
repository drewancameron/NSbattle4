module

public import ParticleMeshMonomial
public import ParticleMeshCubeGrid
public import ParticleMeshCompact
public import ParticleMeshMomentTight

/-! # Joint characteristic functions of the live rank moment and evidence

First pass from monomials to a continuous function of a fixed finite
grid. Then remove the grid by the rank maximum bound. The Gaussian
factor is unchanged at each step. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {p h u : ℝ} {δ : ℕ → ℝ}

def meshGridValue (p h : ℝ) (m : ℕ) (u : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  meshGrid p h m u (fun a => meshTotal M a n ω (meshIndex u n))

theorem meshGridValue_eq (p h : ℝ) (m : ℕ) (hu : 0 < u) (n : ℕ)
    (ω : Noise M.toSamplerData n) :
    meshGridValue M p h m u n ω = meshCubeGrid p h m u (meshCube M p h m u n ω) :=
  (meshCubeGrid_eq p h m hu _ _ (fun _ => rfl)).symm

theorem meshGridValue_measurable (p h : ℝ) (m : ℕ) (hu : 0 < u) (n : ℕ) :
    Measurable (meshGridValue M p h m u n) := by
  rw [show meshGridValue M p h m u n = meshCubeGrid p h m u ∘ meshCube M p h m u n from
    funext (meshGridValue_eq M p h m hu n)]
  exact (meshCubeGrid_continuous p h m u).measurable.comp (meshCube_measurable ..)

private theorem phase_bound (s : ℝ) :
    ‖(Real.exp (-(s^2/2) * lateVariance M) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (lateVariance_pos M).le

theorem meshGridValue_joint (hu : 0 < u) (hp : 0 < p) (hh : 0 < h) (m : ℕ)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) (r s : ℝ) :
    ∃ c : ℂ, Tendsto (fun n => ∫ ω, meshPhase r (meshGridValue M p h m u n ω)
      ∂runLaw M.toSamplerData n) atTop (𝓝 c) ∧
      Tendsto (fun n => ∫ ω, meshPhase r (meshGridValue M p h m u n ω) *
        meshEvidencePhase M δ s n ω ∂runLaw M.toSamplerData n) atTop
          (𝓝 (c * (Real.exp (-(s^2/2) * lateVariance M) : ℂ))) := by
  obtain ⟨x,hx⟩ := M.minimum_zero
  simp_rw [meshGridValue_eq M p h m hu]
  refine mesh_compact M.toSamplerData (meshCube M p h m u) (meshCube_measurable M p h m u)
    (meshEvidencePhase M δ s) (meshEvidencePhase_measurable M δ s)
    (fun _ _ => (meshPhase_norm ..).le) _ (phase_bound M s)
    (fun k => ⟨_,meshCube_limit M hx hp hh u k,meshCube_joint M hx hp hh u hδ hd k s⟩)
    (meshPhase r ∘ meshCubeGrid p h m u) ?_
  exact (show Continuous (meshPhase r) by unfold meshPhase; fun_prop).comp
    (meshCubeGrid_continuous ..)

theorem meshMoment_joint_limit (hu : 0 < u) (hp : 0 < p)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) (r s : ℝ) :
    ∃ c : ℂ, Tendsto (fun n => ∫ ω, meshPhase r (meshMoment M p n ω (meshIndex u n))
      ∂runLaw M.toSamplerData n) atTop (𝓝 c) ∧
      Tendsto (fun n => ∫ ω, meshPhase r (meshMoment M p n ω (meshIndex u n)) *
        meshEvidencePhase M δ s n ω ∂runLaw M.toSamplerData n) atTop
          (𝓝 (c * (Real.exp (-(s^2/2) * lateVariance M) : ℂ))) := by
  refine mesh_char_approx M.toSamplerData _ (fun _ => meshMoment_measurable ..)
    _ (meshEvidencePhase_measurable M δ s)
    (fun _ _ => (meshPhase_norm ..).le) _ (phase_bound M s) r ?_
  intro ε he
  obtain ⟨h,hh,m,hm⟩ := meshMoment_grid M hu hp he he
  exact ⟨meshGridValue M p h m u,meshGridValue_measurable M p h m hu,hm,
    meshGridValue_joint M hu hp hh m hδ hd r s⟩

end ParticleReview.Shrinking
