module

public import ParticleSectionReadable
public import ParticleSectionRandom
public import ParticleSectionIndices
public import ParticleSectionInvariant
public import ParticleSectionResidual
public import ParticleSectionDiscountVar

/-! # Gaussian projection and the remaining drift of a completed total

For arbitrary bounded unit tests the compensated total has a direct
Gaussian limit. The original total has that same limit on the subspace
preserved in conditional mean. For other marks the response theorem
isolates the approximation required of the centred record difference.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Growing
open Pool Location

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z g f : X → ℝ} {F : ℝ → X → Ω → X} {H V : ℝ}

def sectionProjection (π : Measure X) (μ : Measure Ω) (z : X → ℝ) (F : ℝ → X → Ω → X)
    (g : X → ℝ) (a : ℕ → ℕ → X → ℝ) {n : ℕ} (j : ℕ) (ζ : DirectNoise X Ω n) :=
  sectionInitial π g n ζ + (∑ i ∈ Finset.range j, sectionInnovation μ z F (a n i) i ζ) /
    Real.sqrt (population n)

def discounted (f : X → ℝ) (n i : ℕ) (x : X) := remainingWeight n (i+1) * f x

omit [MeasurableSpace X] in
theorem abs_discounted (hb : ∀ x, |f x| ≤ 1) (n i : ℕ) (x : X) :
    |discounted f n i x| ≤ 1 := by
  have hu : 0 < remainingWeight n (i+1) := Real.exp_pos _
  have hl : remainingWeight n (i+1) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (by positivity))
  rw [discounted,abs_mul,abs_of_pos hu]
  exact (mul_le_of_le_one_left (abs_nonneg _) hl).trans (hb x)

def sectionReport (π : Measure X) (z : X → ℝ) (F : ℝ → X → Ω → X)
    (f : X → ℝ) {n : ℕ} (j : ℕ) (ζ : DirectNoise X Ω n) :=
  Real.sqrt (population n) * (History.total z f n j (directHistory z F n ζ) - ∫ x, f x ∂π)

private theorem root_vanish (c : ℝ) :
    Tendsto (fun n => c / Real.sqrt (population n)) atTop (𝓝 0) := by
  have h : Tendsto population atTop atTop := by
    unfold population
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact Tendsto.const_div_atTop (Real.tendsto_sqrt_atTop.comp h) _

def SectionGaussian (π : Measure X) (μ : Measure Ω) [IsProbabilityMeasure π]
    [IsProbabilityMeasure μ] (Y : ∀ n, DirectNoise X Ω n → ℝ) (V : ℝ) :=
  TendstoInDistribution (Ω := DirectNoise X Ω) (m := fun _ => Prod.instMeasurableSpace)
    Y atTop id (directLaw π μ) (gaussianReal 0 V.toNNReal)

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

theorem gaussian_of_projection (hH : 0 ≤ H) (hg : Measurable g) (bg : MemLp g 2 π)
    (a : ℕ → ℕ → X → ℝ) (ha : ∀ n j, Measurable (a n j))
    (ba : ∀ n j x, |a n j x| ≤ 1)
    (hs : Tendsto (fun n => (∑ j ∈ Finset.range (NestedSampling.completed n H),
      sectionVar π z n j (a n j)) / population n) atTop (𝓝 V))
    (J : ∀ n, DirectNoise X Ω n → ℕ) (hm : ∀ n, Measurable (J n))
    (hJ : SectionConsistent π μ H J) (Y : ∀ n, DirectNoise X Ω n → ℝ)
    (hY : ∀ n, Measurable (Y n))
    (he : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (directLaw π μ n).real
      {ζ | ε ≤ |Y n ζ - sectionProjection π μ z F g a (J n ζ) ζ|}) atTop (𝓝 0)) :
    SectionGaussian π μ Y (variance g π + V) := by
  refine tendstoInDistribution_of_row_perturbation
    (S.driving_index hH hg bg a ha ba hs J hm hJ) hY
    (fun n => (measurable_sectionInitial π hg n).add
      (measurable_innovation_index μ S.rank S.draw a ha (hm n))) ?_
  intro ε hε
  simpa [sectionProjection,Real.norm_eq_abs,ofReal_measureReal,ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal (he ε hε)

private theorem simple_transfer (hH : 0 ≤ H) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (J : ∀ n, DirectNoise X Ω n → ℕ) (hm : ∀ n, Measurable (J n))
    (hJ : SectionConsistent π μ H J) (Y : ∀ n, DirectNoise X Ω n → ℝ)
    (hY : ∀ n, Measurable (Y n))
    (he : ∀ n ζ, |Y n ζ - sectionProjection π μ z F f (discounted f) (J n ζ) ζ| ≤
      4 / Real.sqrt (population n)) :
    SectionGaussian π μ Y (variance f π + discountVariance π z H f) := by
  refine S.gaussian_of_projection hH hf (.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ hb)) (discounted f) (fun _ _ => hf.const_mul _) (abs_discounted hb)
    (sectionDiscountVar_sum S.rank S.uniform hf hb hH) J hm hJ Y hY fun ε hε => ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [(root_vanish 4).eventually_lt_const hε] with n hn
  have ht : {ζ | ε ≤ |Y n ζ - sectionProjection π μ z F f (discounted f) (J n ζ) ζ|} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ζ h => (not_lt.mpr h) ((he n ζ).trans_lt hn)
  rw [ht,measureReal_empty]

theorem compensated (hH : 0 ≤ H) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (J : ∀ n, DirectNoise X Ω n → ℕ) (hm : ∀ n, Measurable (J n))
    (hJ : SectionConsistent π μ H J) :
    SectionGaussian π μ (fun n ζ => sectionReport π z F f (J n ζ) ζ -
      discountDrift μ z F f (J n ζ) ζ) (variance f π + discountVariance π z H f) := by
  refine S.simple_transfer hH hf hb J hm hJ _
    (fun n => (((measurable_row_total S.rank S.draw hf (hm n)).sub_const _).const_mul _).sub
      (measurable_discountDrift μ S.rank S.draw hf (hm n))) ?_
  intro n ζ
  rw [sub_sub,add_comm (discountDrift ..)]
  exact (total_discount π μ z F f (J n ζ) ζ hb).trans
    (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))

theorem preserved (hH : 0 ≤ H) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hfix : ∀ a x, z x ≤ a → sectionStep D Q z a f x = f x)
    (J : ∀ n, DirectNoise X Ω n → ℕ) (hm : ∀ n, Measurable (J n))
    (hJ : SectionConsistent π μ H J) :
    SectionGaussian π μ (fun n ζ => sectionReport π z F f (J n ζ) ζ)
      (variance f π + discountVariance π z H f) := by
  refine S.simple_transfer hH hf hb J hm hJ _
    (fun n => ((measurable_row_total S.rank S.draw hf (hm n)).sub_const _).const_mul _) ?_
  intro n ζ
  let P := sectionProjection π μ z F f (discounted f) (J n ζ) ζ
  let A := discountDrift μ z F f (J n ζ) ζ
  refine (abs_sub_le _ (P+A) _).trans ?_
  rw [add_sub_cancel_left]
  exact (add_le_add (total_discount π μ z F f (J n ζ) ζ hb)
    (S.discount_fixed hf hb hfix (J n ζ) ζ)).trans_eq (by ring)

/-- Sufficient approximation of the realised centred record term.
This hypothesis contains neither a Gaussian law nor the completed total. -/
theorem response (hH : 0 ≤ H) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hg : Measurable g) (bg : MemLp g 2 π)
    (a : ℕ → ℕ → X → ℝ) (ha : ∀ n j, Measurable (a n j))
    (ba : ∀ n j x, |a n j x| ≤ 1)
    (hs : Tendsto (fun n => (∑ j ∈ Finset.range (NestedSampling.completed n H),
      sectionVar π z n j (a n j)) / population n) atTop (𝓝 V))
    (J : ∀ n, DirectNoise X Ω n → ℕ) (hm : ∀ n, Measurable (J n))
    (hJ : SectionConsistent π μ H J)
    (hr : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (directLaw π μ n).real {ζ |
      ε ≤ |sectionProjection π μ z F f (discounted f) (J n ζ) ζ +
        discountDeviation π D Q z F f (J n ζ) ζ -
        sectionProjection π μ z F g a (J n ζ) ζ|}) atTop (𝓝 0)) :
    SectionGaussian π μ (fun n ζ => sectionReport π z F f (J n ζ) ζ)
      (variance g π + V) := by
  refine S.gaussian_of_projection hH hg bg a ha ba hs J hm hJ _
    (fun n => ((measurable_row_total S.rank S.draw hf (hm n)).sub_const _).const_mul _)
    fun ε hε => ?_
  have he : 0 < ε/3 := by positivity
  have h := (S.discount_residual_consistent hf hb hH J hJ _ he).add (hr _ he)
  rw [add_zero] at h
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ h
  filter_upwards [(root_vanish 2).eventually_lt_const he] with n hn
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ζ hz
  by_contra h'
  let i := J n ζ
  let L := sectionProjection π μ z F f (discounted f) i ζ
  let R := sectionProjection π μ z F g a i ζ
  let D₁ := discountDrift μ z F f i ζ
  let D₂ := discountDeviation π D Q z F f i ζ
  let T := sectionReport π z F f i ζ
  have ha' : |D₁ - D₂| < ε/3 := lt_of_not_ge fun h1 => h' (.inl h1)
  have hb' : |L + D₂ - R| < ε/3 := lt_of_not_ge fun h2 => h' (.inr h2)
  have hc : |T - (L + D₁)| < ε/3 := (total_discount π μ z F f i ζ hb).trans_lt hn
  change ε ≤ |T - R| at hz
  rw [abs_lt] at ha' hb' hc
  apply (not_lt.mpr hz)
  rw [abs_lt]
  constructor <;> linarith

end SectionRun
end ParticleReview.Growing
