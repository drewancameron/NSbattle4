module

public import ParticleSectionPredictCLT
public import ParticleSectionQuadrature

/-! # Integrated error of the conditional variance

The exceptional sets may change with the row and event. Bounding their
contribution before summation avoids a union over the event indices. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
namespace ParticleReview.Growing
open Pool

private theorem integral_on_good {E : Type} [MeasurableSpace E]
    (P : Measure E) [IsProbabilityMeasure P] (g : E → ℝ) (A : Set E)
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ x, |g x| ≤ 3) (hg : ∀ x, x ∉ A → |g x| ≤ r) :
    (∫ x, |g x| ∂P) ≤ r + 3 * P.real A := by
  let B := toMeasurable P A
  have hm : MeasurableSet B := measurableSet_toMeasurable _ _
  have hi : Integrable (B.indicator (1 : E → ℝ)) P := (integrable_const _).indicator hm
  calc
    _ ≤ ∫ x, r + 3 * (B.indicator (1 : E → ℝ)) x ∂P := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        ((integrable_const _).add (hi.const_mul _)) (ae_of_all _ fun x => ?_)
      dsimp only
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx,Pi.one_apply,mul_one]
        exact (hb x).trans (le_add_of_nonneg_left hr)
      · rw [indicator_of_notMem hx,mul_zero,add_zero]
        exact hg x (fun h => hx (subset_toMeasurable P A h))
    _ = _ := by
      rw [integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,
        integral_indicator_one hm,integral_const,probReal_univ,one_smul]
      simp [B,Measure.real,measure_toMeasurable]

private theorem moment_gap {a b c d r : ℝ} (ha : |a| ≤ 1) (hc : |c| ≤ 1)
    (h1 : |a-c| ≤ r) (h2 : |b-d| ≤ r) :
    |b-a^2 - (d-c^2)| ≤ 3*r := by
  rw [sub_sub_sub_comm,sq_sub_sq]
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  have h := mul_le_mul ((abs_add_le ..).trans ((add_le_add ha hc).trans_eq
    (by norm_num : (1:ℝ)+1 = 2))) h1 (abs_nonneg _) zero_le_two
  linarith

namespace SectionRun

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {ν : Measure W} [IsProbabilityMeasure ν]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z : X → ℝ} {F : ℝ → X → Ω → X} {H : ℝ}
    (S : SectionRun π μ ν D Q z F)
include S

theorem bracket_bound {f : X → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hH : 0 ≤ H) {n j : ℕ} (hj : j ≤ NestedSampling.completed n H) :
    (∫ ζ, |(directPrediction μ z F (fun x => f x ^ 2) (Slice.past z F j ζ).2 -
        (directPrediction μ z F f (Slice.past z F j ζ).2)^2) - sectionVar π z n j f|
      ∂directLaw π μ n) ≤
    3 * predictRadius n H 1 + 6 * ((2 + 4 * (H+1)^2) * (population n)⁻¹) := by
  let g (x) := f x ^ 2
  have bg (x) : |g x| ≤ 1 := by
    unfold g; rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hb x)
  let A (u : X → ℝ) := {ζ | ¬ PredictGood π μ z F u n H 1 ζ}
  have ha := (measureReal_union_le (μ := directLaw π μ n) (A f) (A g)).trans
    (add_le_add (S.prediction hf hb hH zero_le_one n)
      (S.prediction (hf.pow_const 2) bg hH zero_le_one n))
  rw [Real.rpow_neg_one] at ha
  have hn := (budget_bounds hH zero_le_one n).2.2.2
  have hr : 0 ≤ predictRadius n H 1 := by
    have hN0 : 0 < population n := by unfold population; positivity
    unfold predictRadius driftFactor
    positivity
  have bm (ζ : DirectNoise X Ω n) := abs_directPrediction_le μ z F hb (Slice.past z F j ζ).2
  have bi := abs_inflow_le S.rank S.uniform hb n j
  refine (integral_on_good (directLaw π μ n) _ (A f ∪ A g) (mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) hr)
    (fun ζ => ?_) (fun ζ hζ => ?_)).trans ?_
  · have h2 := abs_directPrediction_le μ z F bg (Slice.past z F j ζ).2
    have h3 := sectionVar_mem S.rank S.uniform hf hb n j
    have h4 : |directPrediction μ z F f (Slice.past z F j ζ).2 ^ 2| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (bm ζ)
    exact (abs_sub ..).trans ((add_le_add ((abs_sub ..).trans (add_le_add h2 h4))
      ((abs_of_nonneg h3.1).le.trans h3.2)).trans_eq (by norm_num))
  · have h1 : PredictGood π μ z F f n H 1 ζ := by_contra fun h => hζ (.inl h)
    have h2 : PredictGood π μ z F g n H 1 ζ := by_contra fun h => hζ (.inr h)
    exact moment_gap (bm ζ) bi (h1 j hj).1 (h2 j hj).1
  · linarith

/-- The deterministic test may vary with both the row and the event. -/
theorem bracket_array (f : ℕ → ℕ → X → ℝ) (hf : ∀ n j, Measurable (f n j))
    (hb : ∀ n j x, |f n j x| ≤ 1) (hH : 0 ≤ H) :
    Tendsto (fun n => (∑ j ∈ Finset.range (NestedSampling.completed n H),
      ∫ ζ, |(directPrediction μ z F (fun x => f n j x ^ 2) (Slice.past z F j ζ).2 -
        (directPrediction μ z F (f n j) (Slice.past z F j ζ).2)^2) - sectionVar π z n j (f n j)|
        ∂directLaw π μ n) / population n) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => population n) atTop atTop := by
    unfold population
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n => (population n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hN
  have hl := (((predictRadius_small hH 1).const_mul 3).add
    ((hi.const_mul (2 + 4 * (H+1)^2)).const_mul 6)).const_mul H
  simp only [mul_zero,add_zero] at hl
  refine squeeze_zero (fun n => div_nonneg (Finset.sum_nonneg fun j _ =>
    integral_nonneg fun _ => abs_nonneg _) (by unfold population; positivity)) (fun n => ?_) hl
  have hN0 : 0 < population n := by unfold population; positivity
  have hn := (budget_bounds hH zero_le_one n).2.2.2
  have hr : 0 ≤ predictRadius n H 1 := by
    unfold predictRadius driftFactor
    positivity
  refine (div_le_iff₀' hN0).mpr ((Finset.sum_le_sum fun j hj =>
    S.bracket_bound (hf n j) (hb n j) hH (Finset.mem_range.mp hj).le).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc (population n) H]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hN0.le hH)) (by positivity)

theorem bracket_error {f : X → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hH : 0 ≤ H) :
    Tendsto (fun n => (∑ j ∈ Finset.range (NestedSampling.completed n H),
      ∫ ζ, |(directPrediction μ z F (fun x => f x ^ 2) (Slice.past z F j ζ).2 -
        (directPrediction μ z F f (Slice.past z F j ζ).2)^2) - sectionVar π z n j f|
        ∂directLaw π μ n) / population n) atTop (𝓝 0) :=
  S.bracket_array (fun _ _ => f) (fun _ _ => hf) (fun _ _ => hb) hH

end SectionRun
end ParticleReview.Growing
