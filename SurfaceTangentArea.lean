module

public import SurfaceJacobian
public import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Normalized Hausdorff area of the tangent map of an energy shell -/

@[expose] public section
noncomputable section
open Set Metric MeasureTheory InnerProductSpace Module
open scoped RealInnerProductSpace

namespace NestedSampling.Model
variable {d : ℕ}

/-- Adding a displacement in a fixed unit normal direction changes tangent volume by
the square-root graph factor. -/
private theorem graph_normDet (w : Point d) (hw : ‖w‖ = 1) (z : (ℝ ∙ w)ᗮ)
    (A : (ℝ ∙ w)ᗮ →ₗ[ℝ] Point d) (hA : ∀ e, A e = (e : Point d) + ⟪z, e⟫ • w) :
    A.normDet = Real.sqrt (1 + ‖z‖ ^ 2) := by
  classical
  let b := stdOrthonormalBasis ℝ (ℝ ∙ w)ᗮ
  let u := fun i => ⟪z, b i⟫
  have hgram : Matrix.gram ℝ (fun i => A (b i)) =
      1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit u := by
    ext i j
    have horth (k) : ⟪w, (b k : Point d)⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b k).2
    have horth' (k) : ⟪(b k : Point d), w⟫ = 0 := (real_inner_comm ..).trans (horth k)
    have hbij : ⟪(b i : Point d), (b j : Point d)⟫ = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp b.orthonormal i j
    simp [Matrix.gram_apply, hA, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, horth, horth', hbij, hw,
      Matrix.one_apply, Matrix.mul_apply, u]
    exact mul_comm _ _
  have hsq := A.normDet_sq_eq_det_gram b
  rw [hgram, Matrix.det_one_add_replicateCol_mul_replicateRow] at hsq
  have hdot : u ⬝ᵥ u = ‖z‖ ^ 2 := by
    simpa only [dotProduct, u, ← sq] using b.sum_sq_inner_left z
  rw [hdot] at hsq
  exact (Real.sqrt_eq_iff_mul_self_eq (by positivity) A.normDet_nonneg).mpr
    (by simpa [sq] using hsq.symm) |>.symm

/-- The linear map taking a tangent vector of the unit sphere to its physical
velocity along the energy shell. -/
def radialTangentMap (M : Model d) (m : Point d) (v : ℝ) (w : sphere (0 : Point d) 1) :
    (ℝ ∙ (w : Point d))ᗮ →ₗ[ℝ] Point d :=
  let K := (ℝ ∙ (w : Point d))ᗮ
  let g := gradient M.V (M.shellPoint m v w)
  M.energyRadius m w v • (K.subtype -
    (M.energySlope m w v)⁻¹ • (((innerₛₗ ℝ g).comp K.subtype).smulRight (w : Point d)))

theorem radialTangentMap_apply (M : Model d) (m : Point d) (v : ℝ)
    (w : sphere (0 : Point d) 1) (e : (ℝ ∙ (w : Point d))ᗮ) :
    M.radialTangentMap m v w e =
      M.energyRadius m w v • (e : Point d) +
        (-(M.energyRadius m w v * ⟪gradient M.V (M.shellPoint m v w), (e : Point d)⟫) /
          M.energySlope m w v) • (w : Point d) := by
  simp [radialTangentMap, sub_eq_add_neg, div_eq_mul_inv, smul_smul,
    mul_assoc, mul_left_comm, mul_comm]

/-- Along any differentiable curve of directions, the velocity is tangent to the unit
sphere, and the radial tangent map sends it to the physical shell velocity. -/
theorem hasDerivAt_shellPoint_radialTangentMap (M : Model d) {m : Point d} (hm : M.V m = 0)
    {v : ℝ} (hv : 0 < v) {c : ℝ → sphere (0 : Point d) 1} {t : ℝ} {e : Point d}
    (hc : HasDerivAt (fun s => (c s : Point d)) e t) :
    ∃ he : e ∈ (ℝ ∙ (c t : Point d))ᗮ,
      HasDerivAt (fun s => M.shellPoint m v (c s)) (M.radialTangentMap m v (c t) ⟨e, he⟩) t := by
  have hnorm : (fun s => ⟪(c s : Point d), (c s : Point d)⟫) = fun _ => (1 : ℝ) := by
    funext s
    simp [norm_eq_of_mem_sphere]
  have hinner := hc.inner ℝ hc
  rw [hnorm] at hinner
  have hzero := hinner.unique (hasDerivAt_const t 1)
  rw [real_inner_comm e] at hzero
  refine ⟨Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by linarith), ?_⟩
  rw [M.radialTangentMap_apply]
  exact M.hasDerivAt_shellPoint_along_direction hm hv hc

private theorem finrank_sphere_tangent (w : sphere (0 : Point d) 1) :
    finrank ℝ (ℝ ∙ (w : Point d))ᗮ = d - 1 := by
  have hw : (w : Point d) ≠ 0 := norm_ne_zero_iff.mp ((norm_eq_of_mem_sphere w).trans_ne one_ne_zero)
  have h := (ℝ ∙ (w : Point d)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hw, finrank_euclideanSpace_fin] at h
  omega

/-- The Gram determinant of the actual radial differential gives exactly the
surface factor used in the physical coarea weight. -/
theorem normDet_radialTangentMap (M : Model d) {m : Point d} (hm : M.V m = 0)
    {v : ℝ} (hv : 0 < v) (w : sphere (0 : Point d) 1) :
    (M.radialTangentMap m v w).normDet = M.radialSurfaceFactor m v w := by
  let K := (ℝ ∙ (w : Point d))ᗮ
  let g := gradient M.V (M.shellPoint m v w)
  let b := M.energySlope m w v
  let A := K.subtype - b⁻¹ • (((innerₛₗ ℝ g).comp K.subtype).smulRight (w : Point d))
  have hb : 0 < b := M.energySlope_pos hm w hv
  have hgw : ⟪g, (w : Point d)⟫ = b := (M.energySlope_eq_inner_gradient m w v).symm
  have ht : g - b • (w : Point d) ∈ K := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    simp [inner_sub_left, real_inner_smul_left, hgw, norm_eq_of_mem_sphere w]
  let z : K := ⟨(-b⁻¹) • (g - b • (w : Point d)), K.smul_mem _ ht⟩
  have hA (e : K) : A e = (e : Point d) + ⟪z, e⟫ • (w : Point d) := by
    have he : ⟪(w : Point d), (e : Point d)⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp e.2
    change _ = _ + ⟪(-b⁻¹) • (g - b • (w : Point d)), (e : Point d)⟫ • _
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, he]
    simp [A, sub_eq_add_neg, smul_smul]
  have hz : ‖z‖ ^ 2 = ‖g - b • (w : Point d)‖ ^ 2 / b ^ 2 := by
    change ‖(-b⁻¹) • (g - b • (w : Point d))‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hb)]
    ring
  change (M.energyRadius m w v • A).normDet = _
  rw [LinearMap.normDet_smul, graph_normDet _ (norm_eq_of_mem_sphere w) z A hA,
    hz, M.radial_normal_correction hm hv w, Real.norm_eq_abs,
    abs_of_pos (M.energyRadius_pos hm w hv), finrank_sphere_tangent w]
  unfold radialSurfaceFactor
  ring

/-- The normalized Hausdorff measure of every set in the linearized shell is
the radial surface factor times ordinary volume in the tangent hyperplane. -/
theorem euclideanHausdorffMeasure_radialTangentMap_image (M : Model d) {m : Point d}
    (hm : M.V m = 0) {v : ℝ} (hv : 0 < v) (w : sphere (0 : Point d) 1)
    (s : Set (ℝ ∙ (w : Point d))ᗮ) :
    Measure.euclideanHausdorffMeasure (d - 1) (M.radialTangentMap m v w '' s) =
      ENNReal.ofReal (M.radialSurfaceFactor m v w) * volume s := by
  rw [← finrank_sphere_tangent w,
    LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume, M.normDet_radialTangentMap hm hv]

end NestedSampling.Model
