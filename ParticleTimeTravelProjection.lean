module

public import ParticleTimeSeparationChain
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Dropping one direction from a separated sequence

Write the orthogonal projection in Euclidean coordinates of one
lower dimension. Only pairwise inner products are used afterwards.
-/

@[expose] public section
noncomputable section
open NestedSampling
open scoped RealInnerProductSpace
namespace ParticleReview.Shrinking
variable {d : ℕ}

structure TravelProjection (e : Point (d+1)) where
  f : Point (d+1) → Point d
  dot : ∀ x y, ⟪f x, f y⟫ = ⟪x,y⟫ - ⟪e,x⟫ * ⟪e,y⟫

theorem time_travel_projection {e : Point (d+1)} (he : ‖e‖ = 1) :
    Nonempty (TravelProjection e) := by
  have hn : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  let : Fact (Module.finrank ℝ (Point (d+1)) = d+1) := ⟨finrank_euclideanSpace_fin⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) d hn
  let V := (Submodule.span ℝ ({e} : Set (Point (d+1))))ᗮ
  have hee : ⟪e,e⟫ = 1 := by rw [real_inner_self_eq_norm_sq,he,one_pow]
  have ho (x : Point (d+1)) : x - ⟪e,x⟫ • e ∈ V := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [inner_sub_right,real_inner_smul_right,hee,mul_one,sub_self]
  let p (x : Point (d+1)) : V := ⟨_,ho x⟩
  refine ⟨fun x => b.repr (p x),fun x y => ?_⟩
  rw [b.repr.inner_map_map,Submodule.coe_inner]
  change ⟪x - ⟪e,x⟫ • e,y - ⟪e,y⟫ • e⟫ = _
  rw [inner_sub_right,real_inner_smul_right,inner_sub_left,inner_sub_left,
    real_inner_smul_left,real_inner_smul_left,hee,real_inner_comm e x]
  ring

namespace TravelProjection
variable {e : Point (d+1)} (P : TravelProjection e)

theorem contract (x y : Point (d+1)) : ‖P.f x - P.f y‖ ≤ ‖x-y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  simp only [inner_sub_right,inner_sub_left,P.dot]
  nlinarith only [sq_nonneg (⟪e,x⟫ - ⟪e,y⟫)]

theorem bounds {n : Point (d+1)} (hn : ‖n‖ = 1)
    (h : |⟪e,n⟫| ≤ 1/2) : 1/2 ≤ ‖P.f n‖ ∧ ‖P.f n‖ ≤ 1 := by
  have t := P.dot n n
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hn,one_pow] at t
  constructor
  · apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
    nlinarith only [t,(sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)).mpr h,
      sq_abs ⟪e,n⟫]
  · apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    nlinarith only [t,sq_nonneg ⟪e,n⟫]

theorem error (he : ‖e‖ = 1) (n x y : Point (d+1)) :
    |⟪P.f n,P.f x - P.f y⟫ - ⟪n,x-y⟫| ≤ |⟪e,n⟫| * ‖x-y‖ := by
  have he' := norm_inner_le_norm (𝕜 := ℝ) e (x-y)
  rw [Real.norm_eq_abs,he,one_mul] at he'
  rw [show ⟪P.f n,P.f x-P.f y⟫ - ⟪n,x-y⟫ = -(⟪e,n⟫ * ⟪e,x-y⟫) by
    simp only [inner_sub_right,P.dot]; ring,abs_neg,abs_mul]
  exact mul_le_mul_of_nonneg_left he' (abs_nonneg _)

end TravelProjection
end ParticleReview.Shrinking
