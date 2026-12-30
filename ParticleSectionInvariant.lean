module

public import ParticleSectionDiscount
public import ParticleSectionRoot
import ParticleSectionTotal
import all ConditionalBirth

/-! # Discounted drift of a test preserved by the conditional move

Averaging over all surviving slots omits just one victim, even when the
largest rank is tied. The post-event volume divided by the population
is bounded by the exact deletion width, whose sum is at most one. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Growing.SectionRun
open Pool Menu

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {n : ℕ}
    (S : SectionRun π μ ν D Q z F)
include S

/-- Averaging over both the order and the parent slot costs at most 2/N
against the empirical mean of the current cloud. -/
theorem prediction_fixed (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hfix : ∀ a x, z x ≤ a → sectionStep D Q z a f x = f x) (Y : Label n → X) :
    |directPrediction μ z F f Y - (∑ i, f (Y i)) / population n| ≤ 2 / population n := by
  let R := ∑ i, f (Y i)
  let p := directPrediction μ z F f Y
  have hn : 0 < population n := by unfold population; positivity
  have he : p - R / population n = (p + (((n:ℝ)+1) * p - R)) / population n := by
    rw [sub_div' hn.ne']
    unfold population
    ring
  change |p - R / population n| ≤ _
  rw [he,abs_div,abs_of_pos hn]
  refine div_le_div_of_nonneg_right ((abs_add_le ..).trans
    ((add_le_add (abs_directPrediction_le μ z F hb Y) (show |((n:ℝ)+1)*p-R| ≤ 1 from ?_)).trans_eq
      (by norm_num))) hn.le
  let g := fun e => f (freshBirth z F Y e)
  have hm : Measurable g := hf.comp (measurable_freshBirth S.rank S.draw n).of_uncurry_left
  have hi : Integrable g (directEventLaw μ n) :=
    .of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun _ => hb _)
  change |((n:ℝ)+1) * (∫ e, g e ∂directEventLaw μ n) - R| ≤ 1
  unfold directEventLaw at hi ⊢
  rw [integral_prod _ hi, ← integral_const_mul,
    show R = (∫ _ : OrderCode n, R ∂uniformFinite (OrderCode n)) by simp,
    ← integral_sub (hi.integral_prod_left.const_mul _) (integrable_const R)]
  refine abs_expect_le _ fun o => ?_
  have ho : Integrable (fun e => g (o,e)) ((uniformFinite (Fin (n+1))).prod μ) :=
    .of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable 1
      (ae_of_all _ fun _ => hb _)
  rw [integral_prod _ ho, integral_uniform_seed, mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)]
  let v := victimRank z Y o
  have hs (i : Fin (n+1)) : (∫ e, g (o,i,e) ∂μ) = f (Y (v.succAbove i)) := by
    have hx := Slice.le_cut z Y o (v.succAbove i)
    exact (S.law _ _ hx f 1 hf hb).trans (hfix _ _ hx)
  simp_rw [hs]
  unfold R
  rw [Fin.sum_univ_succAbove (fun i => f (Y i)) v,show ∀ a b : ℝ, a - (b+a) = -b by
    intros; ring,abs_neg]
  exact hb _

/-- The drift correction is negligible at root scale uniformly over every
index, including an index selected from the same stream. -/
theorem discount_fixed (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hfix : ∀ a x, z x ≤ a → sectionStep D Q z a f x = f x)
    (j : ℕ) (ζ : DirectNoise X Ω n) :
    |discountDrift μ z F f j ζ| ≤ 2 / Real.sqrt (population n) := by
  have hn : 0 < population n := by unfold population; positivity
  have hr (k : ℕ) : 0 < remainingWeight n k := Real.exp_pos _
  rw [discountDrift,abs_div,abs_of_pos (Real.sqrt_pos.mpr hn)]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs ..).trans ?_) (Real.sqrt_nonneg _)
  calc
    _ ≤ ∑ i ∈ Finset.range j, eventWeight n (i+1) * 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul,abs_of_pos (hr _)]
      refine (mul_le_mul_of_nonneg_left
        (S.prediction_fixed hf hb hfix (Slice.past z F i ζ).2) (hr _).le).trans ?_
      rw [← mul_div_assoc,mul_comm _ (2:ℝ),mul_div_assoc,mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_right (sub_nonneg.mp (eventWeight_correction n i).1) zero_le_two
    _ ≤ 2 := by
      rw [← Finset.sum_mul,sum_eventWeight]
      linarith [hr j]

end ParticleReview.Growing.SectionRun
