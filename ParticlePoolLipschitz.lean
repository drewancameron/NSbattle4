module

public import ParticlePoolWeight
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # A uniform Lipschitz bound for each fixed positive pool size

On the unit interval the seed coefficient stays positive, even when all
fresh points pass. The root and the finite geometric divisor therefore
give a continuously differentiable quotient on the closed interval.
Both projections in the definition of the coin are nonexpansive. -/

@[expose] public section
noncomputable section
open Finset Set
namespace ParticleReview.Pool
variable {m : ℕ}

theorem hold_lower (m : ℕ) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    1 / ((m:ℝ)+1) ≤ hold m q := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [pow_zero] using single_le_sum (s := range (m+1)) (f := fun i => (1-q)^i)
    (fun i _ => pow_nonneg (sub_nonneg.mpr hq.2) i) (mem_range.mpr (Nat.succ_pos m))

private theorem clamp_bound (x y : ℝ) : |(clamp x).val - (clamp y).val| ≤ |x-y| := by
  simpa only [clamp,Subtype.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul] using
    (LipschitzWith.projIcc (zero_le_one : (0:ℝ) ≤ 1)).dist_le_mul x y

theorem exists_weight_lip (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, |(weight m a).val - (weight m b).val| ≤ C * |a-b| := by
  let S := Icc (0:ℝ) 1
  let R := fun x : ℝ => hold m x ^ (m:ℝ)⁻¹
  let B := fun x : ℝ => ∑ i ∈ range m, R x ^ i
  have he (a : ℝ) : B (clamp a) = divisor m a := rfl
  have hR : ContDiffOn ℝ 1 R S := by
    have hh : ContDiff ℝ 1 (hold m) := by unfold hold; fun_prop
    exact hh.contDiffOn.rpow_const_of_ne fun x hx =>
      (lt_of_lt_of_le (by positivity) (hold_lower m hx)).ne'
  have hB : ContDiffOn ℝ 1 B S :=
    ContDiffOn.sum fun i _ => hR.pow i
  have hp (x) (hx : x ∈ S) : B x ≠ 0 := by
    have h := he x
    rw [clamp,projIcc_of_mem _ hx] at h
    exact h.trans_ne (divisor_pos hm x).ne'
  have ht : ContDiff ℝ 1 (rate m) := by unfold rate; fun_prop
  have hf : ContDiffOn ℝ 1 (fun x => rate m x / B x) S := ht.contDiffOn.div hB hp
  obtain ⟨K,hK⟩ := hf.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨(K:ℝ)+1,by positivity,fun a b => ?_⟩
  have h := hK.dist_le_mul _ (clamp a).2 _ (clamp b).2
  simp only [Real.dist_eq,he] at h
  exact (clamp_bound _ _).trans (h.trans
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) (clamp_bound a b) (abs_nonneg _) (by positivity)))

end ParticleReview.Pool
