module

public import ParticleSectionHigherProjection
public import ParticleSectionHigherDrift
public import ParticleSectionHigherIndex
public import ParticleSectionHigherRatio

/-! # Higher moments of exact completed reports

The exact-width correction costs at most two after scaling for a unit
mark. Both other terms admit common bounds over the completed prefix.
The random index can depend on the entire labelled row. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
open Real (exp sqrt log)
namespace ParticleReview.Growing
open Pool Location

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f L : X → ℝ} {F : ℝ → X → Ω → X} {H δ : ℝ}
    {J : ∀ n, DirectNoise X Ω n → ℕ}

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

theorem total_maximal_lp (hH : 0 ≤ H) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, ∀ {f : X → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      ∀ n, ∃ M : DirectNoise X Ω n → ℝ, MemLp M p (directLaw π μ n) ∧
        lpNorm M p (directLaw π μ n) ≤ C ∧ ∀ ζ j, j ≤ NestedSampling.completed n H →
          |sectionReport π z F f j ζ| ≤ M ζ := by
  obtain ⟨A,hA⟩ := S.projection_maximal_lp hH p hp
  obtain ⟨B,hB⟩ := S.drift_maximal_lp hH p hp
  refine ⟨2 + (A+B),fun {f} hf hb n => ?_⟩
  obtain ⟨U,hu,lu,bu⟩ := hA hf hb (discounted f) (fun _ _ => hf.const_mul _)
    (abs_discounted hb) n
  obtain ⟨V,hv,lv,bv⟩ := hB hf hb n
  have hone : (1:ENNReal) ≤ p := by exact_mod_cast hp
  refine ⟨_,(memLp_const (2:ℝ)).add (hu.add hv),?_,fun ζ j hj => ?_⟩
  · refine (lpNorm_add_le (memLp_const _) hone).trans (add_le_add ?_
      ((lpNorm_add_le hu hone).trans (add_le_add lu lv)))
    rw [lpNorm_const (by positivity) (NeZero.ne _),probReal_univ,Real.one_rpow,
      mul_one,Real.norm_of_nonneg zero_le_two]
  · let R := sectionProjection π μ z F f (discounted f) j ζ + discountDrift μ z F f j ζ
    have he : |sectionReport π z F f j ζ - R| ≤ 2 / sqrt (population n) :=
      total_discount π μ z F f j ζ hb
    have hn : 1 ≤ sqrt (population n) := Real.one_le_sqrt.mpr (by unfold population; linarith)
    have ht := (abs_sub_le (sectionReport π z F f j ζ) R 0)
    rw [sub_zero,sub_zero] at ht
    exact ht.trans (add_le_add (he.trans (div_le_self zero_le_two hn))
      ((abs_add_le ..).trans (add_le_add (bu ζ j hj) (bv ζ j hj))))

/-- Each fixed integer order is bounded uniformly in the population.
There is no consistency hypothesis for this bound. -/
theorem total_lp (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hm : ∀ n, Measurable (J n)) (hc : SectionCapped π μ J) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, ∀ n, MemLp (fun ζ => sectionReport π z F f (J n ζ) ζ) p (directLaw π μ n) ∧
      lpNorm (fun ζ => sectionReport π z F f (J n ζ) ζ) p (directLaw π μ n) ≤ C := by
  obtain ⟨B,hB⟩ := bf
  refine hc.lp (Y := fun n ζ => sectionReport π z F f (J n ζ) ζ)
    (fun n => ((measurable_row_total S.rank S.draw hf (hm n)).sub_const _).const_mul _)
    ⟨B + |∫ x, f x ∂π|,fun n ζ => ?_⟩ p hp (fun {T} hT => ?_)
  · rw [sectionReport,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_sub ..).trans
      (add_le_add (Slice.total_bound hB z _ _) le_rfl)) (Real.sqrt_nonneg _)
  let c := max 1 B
  have hpos : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
  let g (x) := f x / c
  have hg (x) : |g x| ≤ 1 := by
    rw [show g x = _ / c from rfl,abs_div,abs_of_pos hpos]
    exact div_le_one_of_le₀ ((hB x).trans (le_max_right _ _)) hpos.le
  obtain ⟨C,hC⟩ := S.total_maximal_lp hT p hp
  refine ⟨c*C,fun n => ?_⟩
  obtain ⟨M,hi,hl,hd⟩ := hC (hf.div_const c) hg n
  refine ⟨c • M,hi.const_smul c,?_,fun ζ hj => ?_⟩
  · rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hpos.le]
    exact mul_le_mul_of_nonneg_left hl hpos.le
  · have he : (fun x => c * g x) = f := funext fun x => mul_div_cancel₀ _ hpos.ne'
    rw [← he,sectionReport_const_mul,abs_mul,abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left (hd ζ _ hj) hpos.le

/-- Mixed lists can use the same cap, even on a zero denominator. -/
theorem coordinate_lp (hL : Measurable L) (bL : ∃ C : ℝ, ∀ x, |L x| ≤ C)
    (h0 : ∀ x, 0 ≤ L x) (hd : 0 < ∫ x, L x ∂π) (q : SectionCoordinate X)
    (hm : ∀ n, Measurable (J n)) (hc : SectionCapped π μ J) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, ∀ n,
      MemLp (fun ζ => q.value π z L (J n ζ) (directHistory z F n ζ)) p (directLaw π μ n) ∧
      lpNorm (fun ζ => q.value π z L (J n ζ) (directHistory z F n ζ)) p (directLaw π μ n) ≤ C :=
  S.coordinate_lp_of_total hL bL h0 hd hm p hp
    (fun hf bf => S.total_lp hf bf hm hc p hp) q

end SectionRun
end ParticleReview.Growing
