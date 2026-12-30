module

public import ParticleSectionInnovation
import all ParticleLateNoiseMax
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # A deterministic window for bounded martingale differences

The maximum starts at the left endpoint of the window. Comparing two
indices in that window uses the same maximum twice, without conditioning
on either index.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace ParticleReview.Growing

variable {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ m) (Y : ℕ → Ω → ℝ)
    (hm : ∀ j, Measurable[F (j+1)] (Y j)) (hb : ∀ j ω, |Y j ω| ≤ 2)
    (hc : ∀ j, μ[Y j | F j] =ᵐ[μ] 0)

include hm hb hc in
theorem window_maximal (l r : ℕ) :
    ∃ M : Ω → ℝ, MemLp M 2 μ ∧ (∫ ω, M ω ^ 2 ∂μ) ≤ 16 * ((r-l : ℕ) : ℝ) ∧
      ∀ ω i, l ≤ i → i ≤ r →
        |(∑ j ∈ Finset.range i, Y j ω) - ∑ j ∈ Finset.range l, Y j ω| ≤ M ω := by
  let X := fun k ω => ∑ j ∈ Finset.Ico l (min k r), Y j ω
  have hx (k) : Measurable[F k] (X k) := by
    refine Finset.measurable_fun_sum _ fun j hj => (hm j).mono (F.mono ?_) le_rfl
    exact (Finset.mem_Ico.mp hj).2.trans_le (min_le_left _ _)
  have hi (k) : MemLp (Y k) 2 μ :=
    .of_bound ((hm k).mono (F.le _) le_rfl).aestronglyMeasurable 2 (ae_of_all _ (hb k))
  have bx (k ω) : |X k ω| ≤ ((r-l : ℕ) : ℝ) * 2 := by
    refine (Finset.abs_sum_le_sum_abs ..).trans
      ((Finset.sum_le_sum fun i _ => hb i ω).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (Nat.sub_le_sub_right (min_le_right _ _) l)) (by norm_num)
  have ix (k) : MemLp (X k) 2 μ :=
    .of_bound ((hx k).mono (F.le _) le_rfl).aestronglyMeasurable _ (ae_of_all _ (bx k))
  have step (k) (hk : l ≤ k ∧ k < r) : X (k+1) = X k + Y k := by
    funext ω
    simp only [X,min_eq_left (Nat.succ_le_of_lt hk.2),min_eq_left hk.2.le,Finset.sum_Ico_succ_top hk.1,Pi.add_apply]
  have rest (k) (hk : ¬ (l ≤ k ∧ k < r)) : X (k+1) = X k := by
    by_cases h : r ≤ k
    · simp only [X,min_eq_right h,min_eq_right (h.trans (Nat.le_succ k))]
    · have h₁ : min (k+1) r ≤ l := by omega
      have h₂ : min k r ≤ l := by omega
      simp [X,Finset.Ico_eq_empty_of_le h₁,Finset.Ico_eq_empty_of_le h₂]
  have mart : Martingale X F μ := by
    apply martingale_of_condExp_sub_eq_zero_nat
    · exact fun k => (hx k).stronglyMeasurable
    · exact fun k => (ix k).integrable (by norm_num)
    · intro k
      by_cases hk : l ≤ k ∧ k < r
      · rw [step k hk,add_sub_cancel_left]; exact hc k
      · rw [rest k hk,sub_self,condExp_zero]
  have sq (k) : (∫ ω, X k ω ^ 2 ∂μ) ≤ ((min k r - l : ℕ) : ℝ) * 4 := by
    induction k with
    | zero => simp [X]
    | succ k ih =>
      by_cases hk : l ≤ k ∧ k < r
      · have hi' : Integrable (X k * Y k) μ := (ix k).integrable_mul (hi k)
        have hz : (∫ ω, X k ω * Y k ω ∂μ) = 0 := by
          have he : μ[X k * Y k | F k] =ᵐ[μ] 0 := by
            refine (condExp_mul_of_stronglyMeasurable_left (hx k).stronglyMeasurable hi'
              ((hi k).integrable (by norm_num))).trans ?_
            filter_upwards [hc k] with ω hω
            exact mul_eq_zero_of_right _ hω
          exact (integral_condExp (F.le k) (f := X k * Y k)).symm.trans
            ((integral_congr_ae he).trans (by simp))
        have hy : (∫ ω, Y k ω ^ 2 ∂μ) ≤ 4 := by
          refine (integral_mono (hi k).integrable_sq (integrable_const (4:ℝ)) fun ω => ?_).trans_eq
            (by simp)
          exact (sq_le_sq.mpr (by simpa using hb k ω : |Y k ω| ≤ |(2:ℝ)|)).trans_eq (by norm_num)
        have hnext (ω) : X (k+1) ω ^ 2 = X k ω ^ 2 + 2 * (X k ω * Y k ω) + Y k ω ^ 2 := by
          rw [step k hk, Pi.add_apply]; ring
        have hprod : Integrable (fun ω => X k ω * Y k ω) μ := hi'
        have hsum : Integrable (fun ω => X k ω ^ 2 + 2 * (X k ω * Y k ω)) μ :=
          (ix k).integrable_sq.add (hprod.const_mul _)
        simp_rw [hnext]
        rw [integral_add hsum (hi k).integrable_sq,integral_add (ix k).integrable_sq
          (hprod.const_mul _),integral_const_mul,hz,
          show min (k+1) r - l = min k r - l + 1 by omega,Nat.cast_add,Nat.cast_one]
        linarith
      · rw [rest k hk,show min (k+1) r - l = min k r - l by omega]
        exact ih
  have ha (k) := (sq k).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le_sub_right (min_le_right k r) l)) (by norm_num))
  obtain ⟨hm',hb'⟩ := Shrinking.maximal_sq mart (fun ω => by simp [X]) bx ha
  refine ⟨fun ω => ⨆ k, |X k ω|,hm',hb'.trans_eq (by ring),fun ω i hl hr => ?_⟩
  have he : |X i ω| ≤ ⨆ k, |X k ω| :=
    le_ciSup (f := fun k => |X k ω|) ⟨_,forall_mem_range.mpr fun k => bx k ω⟩ i
  simpa only [X,min_eq_left hr,Finset.sum_Ico_eq_sub _ hl] using he

end ParticleReview.Growing
