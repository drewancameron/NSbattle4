module

public import ParticleMeshDisjoint
public import ParticleMeshTelescope
public import ParticleMeshMomentGrid
public import ParticleMeshCharApprox

/-! # The moments of the exponentiated cumulative totals

The grid is uniform in the powered rank. Each increment of the completed
total enters every subsequent coordinate, so its Laplace argument is the
sum of the corresponding powers. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d m : ℕ} (M : Model d) {x : Point d} {p h : ℝ} {δ : ℕ → ℝ}

def meshCube (p h : ℝ) (m : ℕ) (u : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (i : Fin m) : Set.Icc (0:ℝ) 1 :=
  ⟨Real.exp (-meshTotal M (meshLevel p h i.val) n ω (meshIndex u n)),
    Real.exp_nonneg _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (meshTotal_nonneg ..))⟩

theorem meshCube_measurable (p h : ℝ) (m : ℕ) (u : ℝ) (n : ℕ) :
    Measurable (meshCube M p h m u n) :=
  Measurable.of_eval fun i =>
    ((measurable_meshTotal M (meshLevel p h i.val) n (meshIndex u n)).neg.exp).subtype_mk

def meshGridTransform (x : Point d) (p h : ℝ) (k : Fin m → ℕ) : ℂ :=
  ∏ i : Fin m, (Real.exp (-(meshLevel p h i.val - meshLeft p h i.val) *
    meshExponent M x (meshLambda k i)) : ℂ)

theorem meshCube_product (p h u : ℝ) (k : Fin m → ℕ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    (∏ i : Fin m, (((meshCube M p h m u n ω i).val : ℂ)^k i)) =
    ∏ i : Fin m, meshIntervalLaplace M (meshLeft p h i.val) (meshLevel p h i.val)
      (meshLambda k i) n ω (meshIndex u n) := by
  simp only [meshCube,meshIntervalLaplace,← Complex.ofReal_pow,← Real.exp_nat_mul,
    ← Complex.ofReal_prod,← Real.exp_sum,mul_neg,neg_mul,Finset.sum_neg_distrib]
  rw [mesh_telescope p h k (fun a => meshTotal M a n ω (meshIndex u n)) (meshTotal_zero ..)]

def meshEvidencePhase (δ : ℕ → ℝ) (r : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℂ :=
  meshPhase r (Real.sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence))

theorem meshEvidencePhase_measurable (δ : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    Measurable (meshEvidencePhase M δ r n) :=
  (meshPhase_measurable r).comp (((measurable_normalizedRemainder M δ n).sub_const _).const_mul _)

theorem meshCube_joint (hx : M.V x = 0) (hp : 0 < p) (hh : 0 < h) (u : ℝ)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) (k : Fin m → ℕ) (r : ℝ) :
    Tendsto (fun n => ∫ ω, (∏ i, (((meshCube M p h m u n ω i).val : ℂ)^k i)) *
      meshEvidencePhase M δ r n ω ∂runLaw M.toSamplerData n) atTop
      (𝓝 (meshGridTransform M x p h k * (Real.exp (-(r^2/2) * lateVariance M) : ℂ))) := by
  simp_rw [meshCube_product]
  exact mesh_disjoint_joint M hx (Finset.univ : Finset (Fin m))
    (fun i => meshLeft_nonneg hp hh i.val) (fun i => meshLeft_le hp hh i.val)
    (meshLambda_nonneg k) (fun _ _ hij => (lt_or_gt_of_ne hij).imp
      (fun h => meshLevel_le_left hp hh (Fin.lt_def.mp h))
      (fun h => meshLevel_le_left hp hh (Fin.lt_def.mp h)))
    (K := fun n _ => meshIndex u n) (fun _ => measurable_const)
    (fun j => (meshIndex_late u j).mono fun _ e _ => e) hδ hd r

theorem meshCube_limit (hx : M.V x = 0) (hp : 0 < p) (hh : 0 < h) (u : ℝ) (k : Fin m → ℕ) :
    Tendsto (fun n => ∫ ω, ∏ i, (((meshCube M p h m u n ω i).val : ℂ)^k i)
      ∂runLaw M.toSamplerData n) atTop (𝓝 (meshGridTransform M x p h k)) := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  simpa [meshEvidencePhase, meshPhase] using meshCube_joint M hx hp hh u
    (δ := fun n => (population n)⁻¹) (fun n => by unfold population; positivity)
    hN.inv_tendsto_atTop k 0

end ParticleReview.Shrinking
