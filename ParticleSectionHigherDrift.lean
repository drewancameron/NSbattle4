module

public import ParticleSectionMeanSquareLive

/-! # Integer moments of the maximum discounted drift

The sum of absolute scaled prediction errors controls every earlier
weighted prefix. The triangle inequality only uses deterministic event
indices and costs at most the length of the horizon.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
open Real (sqrt)
namespace ParticleReview.Growing
open Pool Location

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z : X → ℝ} {F : ℝ → X → Ω → X} {H : ℝ}

theorem SectionRun.drift_maximal_lp (S : SectionRun π μ ν D Q z F)
    (hH : 0 ≤ H) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, ∀ {f : X → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) → ∀ n,
      ∃ M : DirectNoise X Ω n → ℝ, MemLp M p (directLaw π μ n) ∧
        lpNorm M p (directLaw π μ n) ≤ C ∧ ∀ ζ j, j ≤ NestedSampling.completed n H →
          |discountDrift μ z F f j ζ| ≤ M ζ := by
  obtain ⟨A,hA,hl⟩ := S.live_lp hH p hp
  refine ⟨H * A,fun {f} hf hb n => ?_⟩
  let N := population n
  let I := Finset.range (NestedSampling.completed n H)
  let P := directLaw π μ n
  let d (i : ℕ) (ζ : DirectNoise X Ω n) := directPrediction μ z F f (Slice.past z F i ζ).2 -
    History.liveMean f n i (directHistory z F n ζ)
  let Y (i : ℕ) (ζ : DirectNoise X Ω n) := |sqrt N * d i ζ|
  have hn : 0 < N := by unfold N population; positivity
  have hy (i) (hi : i ∈ I) : MemLp (Y i) p P ∧ lpNorm (Y i) p P ≤ A := by
    obtain ⟨hm,hu⟩ := hl hf hb n i (Finset.mem_range.mp hi).le
    exact ⟨hm.norm,(lpNorm_fun_abs hm.aestronglyMeasurable p).trans_le hu⟩
  refine ⟨N⁻¹ • ∑ i ∈ I, Y i,
    (memLp_finsetSum' I (fun i hi => (hy i hi).1)).const_smul _,?_,?_⟩
  · rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
      inv_mul_le_iff₀ hn]
    refine (lpNorm_sum_le (fun i hi => (hy i hi).1) (by exact_mod_cast hp)).trans
      ((Finset.sum_le_sum fun i hi => (hy i hi).2).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
    unfold I
    rw [Finset.card_range]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hn.le hH)) hA.le
  intro ζ j hj
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  change |(∑ i ∈ Finset.range j, remainingWeight n (i+1) * d i ζ) / sqrt N| ≤ _
  rw [abs_div,abs_of_pos (Real.sqrt_pos.mpr hn),← div_eq_inv_mul,
    div_le_div_iff₀ (Real.sqrt_pos.mpr hn) hn]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) hn.le).trans ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hj) (fun i _ _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)))
  intro i _
  have hw : remainingWeight n (i+1) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (by positivity))
  unfold Y
  rw [abs_mul,abs_of_pos (show 0 < remainingWeight n (i+1) from Real.exp_pos _),
    abs_mul,abs_of_pos (Real.sqrt_pos.mpr hn),mul_comm (sqrt N),mul_assoc _ (sqrt N),
    Real.mul_self_sqrt hn.le]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hw) hn.le

end ParticleReview.Growing
