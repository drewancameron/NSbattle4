module

public import ParticleSectionHigherMax
public import ParticleSectionMeanSquareBound
import all ParticleSectionResponseScale

/-! # Uniform moments of the initial cloud and projected sums

The source at event zero is the initial empirical fluctuation times
the square root of the population. A common majorant controls the
projection through every completed index, including zero. -/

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

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

theorem initial_lp (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (p : ℕ) (hp : 0 < p) (n : ℕ) :
    MemLp (sectionInitial π f n) p (directLaw π μ n) ∧
      lpNorm (sectionInitial π f n) p (directLaw π μ n) ≤ 1 + log 2 + p := by
  have hn : 1 ≤ population n := by unfold population; linarith
  have hn' := zero_lt_one.trans_le hn
  have hs := Real.sqrt_pos.mpr hn'
  have hm := measurable_sectionInitial (Ω := Ω) π hf n
  have he (ζ : DirectNoise X Ω n) : source π μ z F f 0 ζ =
      sectionInitial π f n ζ * sqrt (population n) := by
    rw [sectionInitial,mul_right_comm,Real.mul_self_sqrt hn'.le]
    simp only [source,recordSum,Finset.range_zero,Finset.univ_eq_empty,Finset.sum_empty,
      add_zero,sub_zero,Slice.past,mul_sub,mul_div_cancel₀ _ hn'.ne']
    rfl
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  have ht (u : ℝ) (_ : 0 < u) : (directLaw π μ n).real
      {ζ | 1 + log 2 + 1 * u < |sectionInitial π f n ζ|} ≤ exp (-u) := by
    have ht := source_tail π μ S.rank S.draw n 0 hf hb (inv_pos.mpr hs)
      (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hn))
      ((1 + log 2 + 1 * u) * sqrt (population n))
    refine (measureReal_mono ?_).trans (ht.trans_eq ?_)
    · intro ζ hζ
      simp only [Set.mem_ofPred_eq,he,abs_mul,abs_of_pos hs]
      exact mul_le_mul_of_nonneg_right (le_of_lt hζ) hs.le
    · rw [Nat.cast_zero,add_zero,inv_pow,Real.sq_sqrt hn'.le,mul_inv_cancel₀ hn'.ne',
        mul_comm (1 + log 2 + 1 * u),inv_mul_cancel_left₀ hs.ne',
        show 1 - (1 + log 2 + 1 * u) = -(log 2) + -u by ring,Real.exp_add,
        Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2)]
      ring
  obtain ⟨hi,hb'⟩ := lpNorm_le_add_mul_nat_of_exp_tail p hp
    (continuous_abs.measurable.comp hm) (fun _ => abs_nonneg _) (by positivity) zero_le_one ht
  refine ⟨hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun _ => le_rfl),?_⟩
  rw [← lpNorm_abs hm.aestronglyMeasurable]
  rw [one_mul] at hb'
  exact hb'

/-- The mark used at birth i+1 may depend deterministically on n and i.
The uniform bound is taken before the initial and birth marks are fixed. -/
theorem projection_maximal_lp (hH : 0 ≤ H) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, ∀ {g : X → ℝ}, Measurable g → (∀ x, |g x| ≤ 1) →
      ∀ (a : ℕ → ℕ → X → ℝ), (∀ n i, Measurable (a n i)) → (∀ n i x, |a n i x| ≤ 1) →
      ∀ n, ∃ M : DirectNoise X Ω n → ℝ, MemLp M p (directLaw π μ n) ∧
        lpNorm M p (directLaw π μ n) ≤ C ∧ ∀ ζ j, j ≤ NestedSampling.completed n H →
          |sectionProjection π μ z F g a j ζ| ≤ M ζ := by
  obtain ⟨A,_,hmax⟩ := section_maximal_lp hH p hp
  refine ⟨1 + log 2 + p + A,fun {g} hg bg a ha ba n => ?_⟩
  obtain ⟨M,hi,hl,hm⟩ := hmax (directLaw π μ n) (sectionFiltration X Ω n)
    (fun i => sectionInnovation μ z F (a n i) i)
    (fun i => measurable_sectionInnovation μ S.rank S.draw (ha n i) n i)
    (fun i ζ => by simpa using abs_sectionInnovation_le μ z F (ba n i) i ζ)
    (fun i => condExp_sectionInnovation π μ S.rank S.draw (ha n i) (ba n i) n i) n
  obtain ⟨hg',hl'⟩ := S.initial_lp hg bg p hp n
  refine ⟨_,hg'.norm.add hi,(lpNorm_add_le hg'.norm (by exact_mod_cast hp)).trans ?_,
    fun ζ j hj => (abs_add_le ..).trans (add_le_add le_rfl (hm ζ j hj))⟩
  rw [lpNorm_norm hg'.aestronglyMeasurable]
  exact add_le_add hl' hl

/-- Moments of the deterministic projected variable in equation (6),
using the unscaled backward curve. -/
theorem backward_lp (hH : 0 ≤ H) (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (p : ℕ) (hp : 0 < p) :
    let G := sectionBackwardCurve D Q z f H
    let Y := fun n (ζ : DirectNoise X Ω n) =>
      sectionProjection π μ z F (G 0) (sectionCurve G) (NestedSampling.completed n H) ζ
    ∃ C : ℝ, ∀ n, MemLp (Y n) p (directLaw π μ n) ∧ lpNorm (Y n) p (directLaw π μ n) ≤ C := by
  obtain ⟨c,_,_,G,hc,_,_,hg,bg,_,he⟩ := section_scaled_curve D Q S.rank hH hf bf
  obtain ⟨C,hC⟩ := S.projection_maximal_lp hH p hp
  rw [he]
  refine ⟨c*C, fun n => ?_⟩
  obtain ⟨M,hi,hl,hm⟩ := hC (hg 0) (bg 0) (sectionCurve G) (fun _ _ => hg _)
    (fun _ _ => bg _) n
  let Y := fun ζ : DirectNoise X Ω n =>
    sectionProjection π μ z F (G 0) (sectionCurve G) (NestedSampling.completed n H) ζ
  have hd (ζ) : ‖Y ζ‖ ≤ M ζ := hm ζ _ le_rfl
  have hy : MemLp Y p (directLaw π μ n) :=
    hi.mono' (S.measurable_projection hg H n).aestronglyMeasurable (ae_of_all _ hd)
  have heq : (fun ζ : DirectNoise X Ω n => sectionProjection π μ z F (fun x => c * G 0 x)
      (sectionCurve (fun t x => c * G t x)) (NestedSampling.completed n H) ζ) = c • Y :=
    funext fun ζ => scale_projection π μ z F (G 0) (sectionCurve G) c _ ζ
  dsimp only
  rw [heq]
  refine ⟨hy.const_smul c,?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hc.le]
  exact mul_le_mul_of_nonneg_left ((lpNorm_mono_real hi hd).trans hl) hc.le

end SectionRun
end ParticleReview.Growing
