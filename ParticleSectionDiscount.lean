module

public import ParticleSectionInnovation
public import ParticleSectionLinearity
public import ParticleSectionInitial
import all ParticleSectionTotal

/-! # Discounted innovations and the drift of completed totals

The conditional prediction is taken before revealing the order. The
difference between prediction and the current live average accumulates
with post-event volume weights. Using the exact deletion widths leaves
an explicit correction bounded uniformly over all event indices.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Growing
open Pool Menu Location

variable {X Ω : Type} {n : ℕ}

def discountCorrection (z : X → ℝ) (F : ℝ → X → Ω → X) (f : X → ℝ)
    (i : ℕ) (ζ : DirectNoise X Ω n) :=
  let ξ := directHistory z F n ζ
  (population n * eventWeight n (i+1) - remainingWeight n (i+1)) *
    (f ((ξ i).1 (victimRank z (ξ i).1 (ξ i).2.1)) - History.liveMean f n i ξ)

private theorem correction_le (z : X → ℝ) (F : ℝ → X → Ω → X) (f : X → ℝ)
    (i : ℕ) (ζ : DirectNoise X Ω n) (hb : ∀ x, |f x| ≤ 1) :
    |discountCorrection z F f i ζ| ≤ eventWeight n (i+1) * 2 := by
  have hn := pop_pos n
  obtain ⟨h₀,h₁⟩ := eventWeight_correction n i
  have h := mul_le_mul_of_nonneg_left h₁ hn.le
  have h' := mul_nonneg hn.le h₀
  rw [mul_sub,mul_div_cancel₀ _ hn.ne',mul_div_cancel₀ _ hn.ne'] at h
  rw [mul_sub,mul_div_cancel₀ _ hn.ne'] at h'
  unfold discountCorrection
  dsimp only
  rw [abs_mul,abs_of_nonneg h']
  exact mul_le_mul h ((abs_sub ..).trans ((add_le_add (hb _) (live_bound hb i _)).trans_eq
    (by norm_num))) (abs_nonneg _) (eventWeight_succ_pos n i).le

variable [MeasurableSpace Ω] (μ : Measure Ω) (z : X → ℝ) (F : ℝ → X → Ω → X) (f : X → ℝ)

def discountDrift (j : ℕ) (ζ : DirectNoise X Ω n) :=
  (∑ i ∈ Finset.range j, remainingWeight n (i+1) *
    (directPrediction μ z F f (Slice.past z F i ζ).2 -
      History.liveMean f n i (directHistory z F n ζ))) / Real.sqrt (population n)

private theorem discount_step (i : ℕ) (ζ : DirectNoise X Ω n) :
    let ξ := directHistory z F n ζ
    population n * (History.total z f n (i+1) ξ - History.total z f n i ξ) =
      sectionInnovation μ z F (fun x => remainingWeight n (i+1) * f x) i ζ +
      remainingWeight n (i+1) * (directPrediction μ z F f (Slice.past z F i ζ).2 -
        History.liveMean f n i ξ) + discountCorrection z F f i ζ := by
  have hr := record_increment z f F ζ i
  dsimp only at hr ⊢
  rw [recordSum_succ,add_sub_cancel_left] at hr
  unfold sectionInnovation discountCorrection
  dsimp only
  rw [directPrediction_const_mul,hr,History.total,History.total,History.deadSum,
    History.deadSum,Finset.sum_range_succ,eventWeight,Nat.add_sub_cancel]
  ring

variable [MeasurableSpace X]

/-- The signed correction is exact even for unbounded tests and arbitrary birth rules. -/
theorem total_discount_eq (π : Measure X) (μ : Measure Ω) (z : X → ℝ) (F : ℝ → X → Ω → X)
    (f : X → ℝ) (j : ℕ) (ζ : DirectNoise X Ω n) :
    Real.sqrt (population n) * (History.total z f n j (directHistory z F n ζ) - ∫ x, f x ∂π) -
      (sectionInitial π f n ζ +
        (∑ i ∈ Finset.range j, sectionInnovation μ z F
          (fun x => remainingWeight n (i+1) * f x) i ζ) / Real.sqrt (population n) +
        discountDrift μ z F f j ζ) =
      (∑ i ∈ Finset.range j, discountCorrection z F f i ζ) / Real.sqrt (population n) := by
  let T (i : ℕ) := History.total z f n i (directHistory z F n ζ)
  have he := Finset.sum_congr (s₁ := Finset.range j) rfl (fun i _ => discount_step μ z F f i ζ)
  rw [← Finset.mul_sum, Finset.sum_range_sub T, Finset.sum_add_distrib,
    Finset.sum_add_distrib] at he
  have hi : sectionInitial π f n ζ = Real.sqrt (population n) * (T 0 - ∫ x, f x ∂π) := by
    simp only [T, History.total, History.deadSum, Finset.range_zero, Finset.sum_empty,
      remainingWeight, Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, one_mul, zero_add]
    rfl
  rw [hi,discountDrift]
  have hs := Real.sqrt_pos.mpr (pop_pos n)
  apply (mul_right_cancel₀ hs.ne')
  rw [div_mul_cancel₀ _ hs.ne',sub_mul,add_mul,add_mul,div_mul_cancel₀ _ hs.ne',
    div_mul_cancel₀ _ hs.ne']
  unfold T at *
  linear_combination he + (History.total z f n j (directHistory z F n ζ) -
    History.total z f n 0 (directHistory z F n ζ)) * Real.sq_sqrt (pop_pos n).le

theorem total_discount (π : Measure X) (μ : Measure Ω) (z : X → ℝ) (F : ℝ → X → Ω → X)
    (f : X → ℝ) (j : ℕ) (ζ : DirectNoise X Ω n) (hb : ∀ x, |f x| ≤ 1) :
    |Real.sqrt (population n) * (History.total z f n j (directHistory z F n ζ) - ∫ x, f x ∂π) -
      (sectionInitial π f n ζ +
        (∑ i ∈ Finset.range j, sectionInnovation μ z F
          (fun x => remainingWeight n (i+1) * f x) i ζ) / Real.sqrt (population n) +
        discountDrift μ z F f j ζ)| ≤ 2 / Real.sqrt (population n) := by
  rw [total_discount_eq, abs_div, abs_of_pos (Real.sqrt_pos.mpr (pop_pos n))]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_sum fun i _ => correction_le z F f i ζ hb).trans ?_)) (Real.sqrt_nonneg _)
  rw [← Finset.sum_mul,sum_eventWeight]
  linarith [remain_pos n j]

end ParticleReview.Growing
