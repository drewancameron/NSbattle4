module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Geometric weights at two live labels

Index zero is the first deletion. When the first strict crossing is
at index J, summing the remaining weights gives the discount 2⁻ᴶ.
The tail is zero if the threshold is never crossed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace ParticleReview

def geometricEvidence (l : ℕ → ℝ) := ∑' j : ℕ, (1/2:ℝ)^(j+1) * l j

def geometricTail (l : ℕ → ℝ) (u : ℝ) :=
  geometricEvidence (fun j => if u < l j then 1 else 0)

private theorem weights_sum : HasSum (fun j : ℕ => (1/2:ℝ)^(j+1)) 1 := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).mul_right (1/2:ℝ)
  norm_num [pow_succ] at h ⊢
  exact h

theorem geometricEvidence_hasSum {l : ℕ → ℝ} (hl : ∀ j, l j ∈ Icc (0:ℝ) 1) :
    HasSum (fun j : ℕ => (1/2:ℝ)^(j+1) * l j) (geometricEvidence l) := by
  apply Summable.hasSum
  exact Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (hl j).1)
    (fun j => mul_le_of_le_one_right (by positivity) (hl j).2) weights_sum.summable

theorem geometricEvidence_mem {l : ℕ → ℝ} (hl : ∀ j, l j ∈ Icc (0:ℝ) 1) :
    geometricEvidence l ∈ Icc (0:ℝ) 1 :=
  ⟨tsum_nonneg fun j => mul_nonneg (by positivity) (hl j).1,
    hasSum_le (fun j => mul_le_of_le_one_right (by positivity) (hl j).2)
      (geometricEvidence_hasSum hl) weights_sum⟩

theorem geometricTail_mem (l : ℕ → ℝ) (u : ℝ) :
    geometricTail l u ∈ Icc (0:ℝ) 1 :=
  geometricEvidence_mem fun j => by split <;> simp

theorem geometricTail_zero {l : ℕ → ℝ} {u : ℝ} (h : ∀ j, ¬ u < l j) :
    geometricTail l u = 0 := by simp [geometricTail,geometricEvidence,h]

theorem geometricTail_eq {l : ℕ → ℝ} {u : ℝ} {J : ℕ} (h : ∀ j, u < l j ↔ J ≤ j) :
    geometricTail l u = (1/2:ℝ)^J := by
  let f := fun j => if u < l j then (1:ℝ) else 0
  have hs := (geometricEvidence_hasSum (l := f) (by intro j; unfold f; split <;> simp)).summable
  have hz : (∑ j ∈ Finset.range J, (1/2:ℝ)^(j+1) * f j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    simp [f,h,(Finset.mem_range.mp hj).not_ge]
  have ht (j : ℕ) : (1/2:ℝ)^(j+J+1) * f (j+J) = (1/2:ℝ)^J * (1/2:ℝ)^(j+1) := by
    rw [show f (j+J) = 1 from ite_eq_left ((h _).mpr (Nat.le_add_left _ _)),mul_one,
      show j+J+1 = J+(j+1) by omega,pow_add]
  change geometricEvidence f = _
  rw [geometricEvidence,← hs.sum_add_tsum_nat_add J,hz,zero_add]
  simp_rw [ht]
  rw [tsum_mul_left,weights_sum.tsum_eq,mul_one]

theorem geometricEvidence_layer {l : ℕ → ℝ} (hl : ∀ j, l j ∈ Icc (0:ℝ) 1) :
    geometricEvidence l = ∫ u in Ioo (0:ℝ) 1, geometricTail l u := by
  let F (j : ℕ) (u : ℝ) := (1/2:ℝ)^(j+1) * if u < l j then 1 else 0
  have hi (j) : IntegrableOn (F j) (Ioo 0 1) := by
    have hm : Measurable (F j) := measurable_const.mul
      (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const)
    refine IntegrableOn.of_bound measure_Ioo_lt_top hm.aestronglyMeasurable ((1/2:ℝ)^(j+1))
      (ae_of_all _ fun u => ?_)
    unfold F
    split <;> simp
  have he (j) : (∫ u in Ioo (0:ℝ) 1, F j u) = (1/2:ℝ)^(j+1) * l j := by
    have hf : F j = fun u => (1/2:ℝ)^(j+1) * (Iio (l j)).indicator (1 : ℝ → ℝ) u := by
      funext u; simp [F,indicator]
    rw [hf,integral_const_mul,integral_indicator_one measurableSet_Iio,
      measureReal_def,Measure.restrict_apply measurableSet_Iio,Iio_inter_Ioo,
      min_eq_left (hl j).2,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal (hl j).1]
  have hs : Summable (fun j => ∫ u in Ioo (0:ℝ) 1, ‖F j u‖) := by
    have hn j u : 0 ≤ F j u := by unfold F; split <;> positivity
    simp_rw [Real.norm_of_nonneg (hn _ _),he]
    exact (geometricEvidence_hasSum hl).summable
  exact ((geometricEvidence_hasSum hl).tsum_eq.symm.trans (tsum_congr fun j => (he j).symm)).trans
    (integral_tsum_of_summable_integral_norm hi hs)

end ParticleReview
