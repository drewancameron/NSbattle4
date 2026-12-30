module

public import ParticleSliceExchange
public import ParticleSliceStage
public import ParticlePoolProduct

/-! # Three attempts on a rank band

For a cut between c and 2c, write d for the passing fraction of the
upper cell. The first exchange sends all upper seeds to the lower cell.
Redraw the lower cell. A final exchange activated with probability
1/(1+d) removes the remaining dependence on the starting cell. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Slice

variable {X : Type} [MeasurableSpace X] {z f : X → ℝ} {a c B : ℝ}

def coin (μ : Measure X) (z : X → ℝ) (a : ℝ) : Mix.Weight :=
  let d := Pool.mass μ z a
  have hd : 0 ≤ d := integral_nonneg fun y => ite_nonneg zero_le_one le_rfl
  ⟨1 / (1+d), by positivity, div_le_self zero_le_one (le_add_of_nonneg_right hd)⟩

theorem continuous_coin {μ π : Measure X} [IsProbabilityMeasure μ] (hm : μ ≪ π)
    (hz : Measurable z) (h : π.map z = unitDraw) : Continuous (coin μ z) := by
  apply Continuous.subtype_mk
  exact continuous_const.div (continuous_const.add (Pool.continuous_mass_of_ac hm hz h))
    (fun a => by
      have hd : 0 ≤ Pool.mass μ z a := integral_nonneg fun y => ite_nonneg zero_le_one le_rfl
      positivity)

theorem coin_eq (μ : Measure X) (z : X → ℝ) (a : ℝ) :
    (coin μ z a).val * Pool.mass μ z a = 1 - (coin μ z a).val := by
  have hd : 0 ≤ Pool.mass μ z a := integral_nonneg fun y => ite_nonneg zero_le_one le_rfl
  change 1 / (1+Pool.mass μ z a) * Pool.mass μ z a = 1 - 1 / (1+Pool.mass μ z a)
  field_simp
  ring

def always (π : Measure X) (K : Kernel X X) [IsMarkovKernel K] (h : K.IsReversible π) :
    Stage π := ⟨K,inferInstance,h,fun _ => ⟨1,zero_le_one,le_rfl⟩,continuous_const⟩

variable (π : Measure X) [IsProbabilityMeasure π] (hz : Measurable z)
    (h : π.map z = unitDraw) (hc : 0 < c) (hu : c ≤ 1/2)

def first : Stage π := always π _ (swap_reversible π hz h hc hu)
def middle : Stage π := always π _ (inner_reversible π hz h hc hu)
def last : Stage π := by
  let := cond_U π hz h hc hu
  exact ⟨swap π hz h hc hu,inferInstance,swap_reversible π hz h hc hu,
    coin π[|U z c] z,continuous_coin cond_absolutelyContinuous hz h⟩

def band := [first π hz h hc hu, middle π hz h hc hu, last π hz h hc hu]

theorem first_eq (a : ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (x : X) :
    (first π hz h hc hu).op z a f x =
      ∫ y, f (if z y < a then y else x) ∂swap π hz h hc hu x := by
  rw [Stage.op_eq _ hz a hf hb]
  simp only [first,always,one_mul,sub_self,zero_mul,add_zero]

theorem middle_eq (a : ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (x : X) :
    (middle π hz h hc hu).op z a f x =
      ∫ y, f (if z y < a then y else x) ∂inner π hz h hc hu x := by
  rw [Stage.op_eq _ hz a hf hb]
  simp only [middle,always,one_mul,sub_self,zero_mul,add_zero]

omit [IsProbabilityMeasure π] in
include hz in
theorem below (ha : c ≤ a) (x : X) (f : X → ℝ) :
    (∫ y, f (if z y < a then y else x) ∂π[|C z c]) = ∫ y, f y ∂π[|C z c] := by
  apply integral_congr_ae
  filter_upwards [ae_cond_mem (μ := π) (measurable_C hz c)] with y hy
  rw [ite_eq_left (lt_of_lt_of_le (show z y < c from hy) ha)]

include hz in
theorem censored_mean (a : ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (v : ℝ) :
    (∫ y, if z y < a then f y else v ∂π) =
      (∫ y, if z y < a then f y else 0 ∂π) + (1 - Pool.mass π z a) * v := by
  have hs : MeasurableSet {y | z y < a} := measurableSet_lt hz measurable_const
  have hi : Integrable f π := .of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  have hj : Integrable (fun y => if z y < a then f y else 0) π := hi.indicator hs
  have hk : Integrable (fun y => if z y < a then (1:ℝ) else 0) π :=
    (integrable_const _).indicator hs
  have e (y) : (if z y < a then f y else v) = (if z y < a then f y else 0) +
      (1 - (if z y < a then (1:ℝ) else 0)) * v := by split <;> simp
  simp_rw [e]
  have ht : Integrable (fun y => 1 - (if z y < a then (1:ℝ) else 0)) π :=
    (integrable_const (1 : ℝ)).sub hk
  rw [integral_add hj (ht.mul_const v),integral_mul_const,
    integral_sub (integrable_const _) hk,integral_const,probReal_univ,one_smul]
  rfl

end ParticleReview.Slice
