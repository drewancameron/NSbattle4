module

public import ParticleSectionLimit

/-! # The right endpoint correction of the innovation projection

The backward identity counts a birth once the event has completed.
Subtracting the predictable part turns the resulting sum into the
projection at the right endpoints, on each labelled stream. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Growing
open Pool

variable {X Ω W : Type} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace W]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {B G : ℝ → X → ℝ} {H C c : ℝ} {n : ℕ}

omit [MeasurableSpace Ω] in
private theorem initial_add_primitive (π : Measure X) [IsProbabilityMeasure π]
    (z : X → ℝ) (F : ℝ → X → Ω → X) (hf : Measurable f) (bf : ∀ x, |f x| ≤ c)
    {g : X → ℝ} (hg : Measurable g) (bg : ∀ x, |g x| ≤ C) (ζ : DirectNoise X Ω n) :
    sectionInitial π (fun x => f x + g x) n ζ - sectionInitial π f n ζ =
      (recordSum z g (Slice.past z F 0 ζ) - population n * ∫ x, g x ∂π) /
        Real.sqrt (population n) := by
  have hi : Integrable f π := .of_bound hf.aestronglyMeasurable c (ae_of_all _ bf)
  have hj : Integrable g π := .of_bound hg.aestronglyMeasurable C (ae_of_all _ bg)
  have hn : 0 < population n := by unfold population; positivity
  rw [sectionInitial, sectionInitial, Finset.sum_add_distrib, integral_add hi hj,
    ← mul_sub, eq_div_iff (Real.sqrt_pos.mpr hn).ne', mul_right_comm, Real.mul_self_sqrt hn.le]
  simp only [recordSum, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Slice.past]
  change _ = (∑ i, g (ζ.1 i)) - _
  rw [mul_sub, mul_sub, mul_sub, mul_div_cancel₀ _ hn.ne', mul_div_cancel₀ _ hn.ne']
  ring

/-- Exact exchange of the primitive's projection with the centred record.
The conditional prediction is taken before revealing even the fresh order. -/
theorem SectionRun.projection_exchange (S : SectionRun π μ ν D Q z F)
    (hH : 0 ≤ H) (hf : Measurable f) (bf : ∀ x, |f x| ≤ c)
    (hB : Measurable (Function.uncurry B)) (hb : ∀ s x, |B s x| ≤ C)
    (hG : ∀ s ∈ Icc 0 H, ∀ x, G s x = Real.exp (-s) * f x + sectionPrimitive B H s x)
    (ζ : DirectNoise X Ω n) :
    let P := sectionPrimitive B H
    let R (s : ℝ) := recordSum z (B s) (Slice.past z F (NestedSampling.completed n s) ζ) -
      fluid π z n (NestedSampling.completed n s) (B s)
    IntegrableOn R (Ioc 0 H) ∧
    sectionProjection π μ z F (G 0) (sectionCurve G) (NestedSampling.completed n H) ζ -
      sectionProjection π μ z F f (discounted f) (NestedSampling.completed n H) ζ =
      ((∫ s in Ioc 0 H, R s) - ∑ i ∈ Finset.range (NestedSampling.completed n H),
        (directPrediction μ z F (P ((i+1:ℝ)/population n)) (Slice.past z F i ζ).2 -
          inflow π z n i (P ((i+1:ℝ)/population n)))) / Real.sqrt (population n) := by
  intro P R
  obtain ⟨hi,he⟩ := section_backward π z F hB hb hH ζ
  rw [intervalIntegral.integral_of_le hH] at he
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hH).mp hi, ?_⟩
  have hm (s : ℝ) (hs : s ≤ H) : Measurable (P s) := by
    change Measurable (fun x => ∫ t in s..H, B t x)
    simp only [intervalIntegral.integral_of_le hs]
    exact (hB.stronglyMeasurable.integral_prod_left (μ := volume.restrict (Ioc s H))).measurable
  have hp (s : ℝ) (x : X) : |P s x| ≤ C * |H-s| := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hb t x)
  have h0 : G 0 = fun x => f x + P 0 x := by
    funext x
    simpa only [neg_zero, Real.exp_zero, one_mul] using hG 0 ⟨le_rfl,hH⟩ x
  let a (i : ℕ) := (i+1:ℝ) / population n
  have hn : 0 < population n := by unfold population; positivity
  have step (i : ℕ) (hi : i ∈ Finset.range (NestedSampling.completed n H)) :
      sectionInnovation μ z F (sectionCurve G n i) i ζ -
        sectionInnovation μ z F (discounted f n i) i ζ =
      (P (a i) (eventBirth z F n i ζ) - inflow π z n i (P (a i))) -
        (directPrediction μ z F (P (a i)) (Slice.past z F i ζ).2 -
          inflow π z n i (P (a i))) := by
    have ha : a i ≤ H := by
      unfold a
      rw [div_le_iff₀' hn, ← Nat.cast_succ]
      exact (Nat.cast_le.mpr (Finset.mem_range.mp hi : i+1 ≤ NestedSampling.completed n H)).trans
        (Nat.floor_le (mul_nonneg hn.le hH))
    have hx : sectionCurve G n i = fun x => discounted f n i x + P (a i) x := by
      funext x
      have hw : remainingWeight n (i+1) = Real.exp (-(a i)) := by
        simp only [remainingWeight, a, population, Nat.cast_succ, neg_div]
      rw [discounted, hw]
      exact hG (a i) ⟨by unfold a; positivity, ha⟩ x
    have hd : Measurable (discounted f n i) := hf.const_mul _
    have bd (x : X) : |discounted f n i x| ≤ |remainingWeight n (i+1)| * c :=
      (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (bf x) (abs_nonneg _))
    rw [hx, sectionInnovation, sectionInnovation,
      directPrediction_add μ S.rank S.draw hd bd (hm _ ha) (hp _)]
    ring
  rw [sectionProjection, sectionProjection, add_sub_add_comm, h0,
    initial_add_primitive π z F hf bf (hm 0 hH) (hp 0) ζ, ← sub_div,
    ← Finset.sum_sub_distrib, Finset.sum_congr rfl step, Finset.sum_sub_distrib, ← add_div,
    he, add_sub_assoc]

end ParticleReview.Growing
