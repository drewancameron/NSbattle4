module

public import ParticleSectionLimit
public import ParticleSectionPrimitiveUnique
import all ParticleSectionCenter

/-! # A backward equation with a vanishing boundary mark

The primitive integrates only over later, smaller strict cuts. This
support condition will allow a quadratic strip estimate for the
prediction term. All bounds here are after a common normalisation. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
open Real (exp sqrt)
namespace ParticleReview.Growing
open Pool Location

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {B : ℝ → X → ℝ} {H K s : ℝ} {n j : ℕ}

structure SectionEquation (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] (z f : X → ℝ)
    (B : ℝ → X → ℝ) (H K : ℝ) : Prop extends SectionVolterra D Q z f B H K where
  horizon : 0 ≤ H
  mark : Measurable f
  unit : ∀ x, |f x| ≤ 1
  primitive : ∀ u ∈ Icc 0 H, ∀ x, |sectionPrimitive B H u x| ≤ 1

/-- Clamp only the final partial cell. Every completed birth uses its right endpoint. -/
def responseTime (n j : ℕ) (H : ℝ) := min (((j:ℝ)+1) / population n) H

theorem responseTime_mem (hH : 0 ≤ H) (n j : ℕ) : responseTime n j H ∈ Icc 0 H :=
  ⟨le_min (by unfold population; positivity) hH,min_le_right _ _⟩

theorem responseTime_eq (hH : 0 ≤ H) (hj : j < NestedSampling.completed n H) :
    responseTime n j H = ((j:ℝ)+1) / population n := by
  have he := event_time_le hH (show j+1 ≤ NestedSampling.completed n H from hj)
  rw [Nat.cast_succ] at he
  exact min_eq_left he

theorem response_exp {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |exp (-s) - exp (-t)| ≤ |s-t| := by
  have h {s t : ℝ} (hs : 0 ≤ s) : exp (-s) - exp (-t) ≤ |s-t| := by
    rw [show exp (-s) - exp (-t) = exp (-s) * (1 - exp (s-t)) by
      rw [mul_sub,mul_one,← Real.exp_add,show -s + (s-t) = -t by ring] ]
    refine (mul_le_mul_of_nonneg_left (show 1 - exp (s-t) ≤ |s-t| by
      linarith [Real.add_one_le_exp (s-t), neg_le_abs (s-t)]) (Real.exp_pos _).le).trans
        (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by linarith)))
  exact abs_sub_le_iff.mpr ⟨h hs, (h ht).trans_eq (abs_sub_comm ..)⟩

theorem response_clock (n : ℕ) (hs : s ∈ Icc 0 H) :
    let i := NestedSampling.completed n s
    i ≤ NestedSampling.completed n H ∧ exp (-s) ≤ radius n i ∧
    |exp (-s) - radius n i| ≤ (H+1) / population n ∧
    |responseTime n i H - s| ≤ 1 / population n ∧
    |remainingWeight n (i+1) - exp (-s)| ≤ 1 / population n := by
  intro i
  have hn : 0 < population n := by unfold population; positivity
  have hH := hs.1.trans hs.2
  have hi : i ≤ NestedSampling.completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2 hn.le)
  have hlo : i / population n ≤ s := event_time_le hs.1 le_rfl
  have hhi : s ≤ ((i:ℝ)+1) / population n := (le_div_iff₀' hn).mpr (Nat.lt_floor_add_one _).le
  have ht : |((i:ℝ)+1) / population n - s| ≤ 1 / population n := by
    rw [abs_of_nonneg (sub_nonneg.mpr hhi),add_div]
    linarith
  refine ⟨hi,?_,?_,?_,?_⟩
  · rw [radius_slow,Real.exp_le_exp,neg_le_neg_iff]
    exact (sub_nonneg.mp (slow_gap hH hi).1).trans hlo
  · rw [abs_sub_comm,add_div]
    refine (abs_sub_le _ (exp (-(i:ℝ) / population n)) _).trans
      (add_le_add (radius_gap hH hi) ?_)
    rw [neg_div]
    refine (response_exp (by positivity) hs.1).trans ?_
    rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
    rw [add_div] at hhi
    linarith
  · rw [responseTime, abs_of_nonneg (sub_nonneg.mpr (le_min hhi hs.2))]
    linarith [min_le_left (((i:ℝ)+1) / population n) H,le_abs_self (((i:ℝ)+1) / population n - s)]
  · rw [remainingWeight,Nat.cast_succ,neg_div]
    exact (response_exp (by positivity) hs.1).trans ht

/-- The step function integrated in the finite backward comparison. -/
def responseStep (π : Measure X) (μ : Measure Ω) (z : X → ℝ) (F : ℝ → X → Ω → X)
    (f : X → ℝ) (B : ℝ → X → ℝ) (H : ℝ) (j : ℕ) (ζ : DirectNoise X Ω n) :=
  let Y := (Slice.past z F j ζ).2
  let P := sectionPrimitive B H (responseTime n j H)
  population n * (remainingWeight n (j+1) *
    (directPrediction μ z F f Y - History.liveMean f n j (directHistory z F n ζ)) +
    (directPrediction μ z F P Y - inflow π z n j P))

def responseError (π : Measure X) (μ : Measure Ω) (z : X → ℝ) (F : ℝ → X → Ω → X)
    (f : X → ℝ) (B : ℝ → X → ℝ) (H s : ℝ) (ζ : DirectNoise X Ω n) :=
  let j := NestedSampling.completed n s
  recordSum z (B s) (Slice.past z F j ζ) - fluid π z n j (B s) -
    responseStep π μ z F f B H j ζ

end ParticleReview.Growing
