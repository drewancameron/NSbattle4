module

public import ParticleSectionBracket
public import ParticleSectionInitial
public import ParticleSectionInnovation
public import ParticleBatchDrivingArray

/-! # Gaussian driving noise for the direct shared-section history

The tests in a row can be different at every birth. Their deterministic
variance sum is the only limit required. The physical initial mark is
chosen separately and may be any square-integrable measurable function.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Growing
open Pool

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z g f : X → ℝ} {F : ℝ → X → Ω → X} {H V : ℝ}

def sectionNoise (μ : Measure Ω) (z : X → ℝ) (F : ℝ → X → Ω → X)
    (a : ℕ → ℕ → X → ℝ) (H : ℝ) (n : ℕ) (ζ : DirectNoise X Ω n) :=
  (∑ j ∈ Finset.range (NestedSampling.completed n H),
    sectionInnovation μ z F (a n j) j ζ) / Real.sqrt (population n)

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

/-- Asymptotic Gaussian factorisation against arbitrary bounded
statistics measurable before the first order is drawn. -/
theorem factor (hH : 0 ≤ H) (a : ℕ → ℕ → X → ℝ)
    (ha : ∀ n j, Measurable (a n j)) (ba : ∀ n j x, |a n j x| ≤ 1)
    (hs : Tendsto (fun n => (∑ j ∈ Finset.range (NestedSampling.completed n H),
      sectionVar π z n j (a n j)) / population n) atTop (𝓝 V))
    (A : ∀ n, DirectNoise X Ω n → ℂ)
    (hA : ∀ n, Measurable[sectionFiltration X Ω n 0] (A n))
    (bA : ∀ n ζ, ‖A n ζ‖ ≤ 1) (u : ℝ) :
    Tendsto (fun n => (∫ ζ, A n ζ * Complex.exp
        ((u * sectionNoise μ z F a H n ζ : ℝ) * Complex.I) ∂directLaw π μ n) -
      (∫ ζ, A n ζ ∂directLaw π μ n) * (Real.exp (-(u^2/2)*V) : ℂ)) atTop (𝓝 0) := by
  let Y (n j : ℕ) := sectionInnovation (n := n) μ z F (a n j) j
  let v (n j : ℕ) := sectionVar π z n j (a n j)
  let K (n : ℕ) := NestedSampling.completed n H
  have hp (n) : 0 < population n := by unfold population; positivity
  have ht : Tendsto population atTop atTop := by
    unfold population
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hk (n) : (K n : ℝ) ≤ H * population n := by
    rw [mul_comm]
    exact Nat.floor_le (mul_nonneg (hp n).le hH)
  have hv (n j) := sectionVar_mem S.rank S.uniform (ha n j) (ba n j) n j
  have he : Tendsto (fun n => (∑ j ∈ Finset.range (K n), ∫ ζ, |(directLaw π μ n)[
      Y n j * Y n j | sectionFiltration X Ω n j] ζ - v n j| ∂directLaw π μ n) /
        population n) atTop (𝓝 0) := by
    refine (S.bracket_array a ha ba hH).congr fun n => ?_
    apply congrArg (fun x : ℝ => x / population n)
    refine Finset.sum_congr rfl fun j _ => integral_congr_ae ?_
    filter_upwards [condExp_sectionInnovation_mul π μ S.rank S.draw (ha n j) (ba n j) n j]
      with ζ hζ
    dsimp only [Y,v]
    rw [hζ]
  have h := Batch.array_charFun_gaussian_limit (Ω := DirectNoise X Ω)
    (mΩ := fun _ => Prod.instMeasurableSpace) (directLaw π μ) (sectionFiltration X Ω)
    population hp ht K hk A hA bA Y
    (fun n j => measurable_sectionInnovation μ S.rank S.draw (ha n j) n j)
    (fun n j => abs_sectionInnovation_le μ z F (ba n j) j)
    (fun n j => condExp_sectionInnovation π μ S.rank S.draw (ha n j) (ba n j) n j)
    v (fun n j => (hv n j).1) (fun n j => (hv n j).2) hs he u
  refine h.congr fun n => ?_
  simp only [sectionNoise,Y,K,div_mul_eq_mul_div,mul_div_assoc]

theorem driving (hH : 0 ≤ H) (hg : Measurable g) (bg : MemLp g 2 π)
    (a : ℕ → ℕ → X → ℝ) (ha : ∀ n j, Measurable (a n j))
    (ba : ∀ n j x, |a n j x| ≤ 1)
    (hs : Tendsto (fun n => (∑ j ∈ Finset.range (NestedSampling.completed n H),
      sectionVar π z n j (a n j)) / population n) atTop (𝓝 V)) :
    TendstoInDistribution (Ω := DirectNoise X Ω) (m := fun _ => Prod.instMeasurableSpace)
      (fun n ζ => sectionInitial π g n ζ + sectionNoise μ z F a H n ζ) atTop id
      (directLaw π μ) (gaussianReal 0 (variance g π + V).toNNReal) := by
  have hv : 0 ≤ V := ge_of_tendsto hs (.of_forall fun n => div_nonneg
    (Finset.sum_nonneg fun j _ => (sectionVar_mem S.rank S.uniform (ha n j) (ba n j) n j).1)
    (by unfold population; positivity))
  apply section_initial_add π μ (fun n => sectionFiltration X Ω n 0)
    (section_initial_measurable X Ω) hg bg _ _ hv (S.factor hH a ha ba hs)
  exact fun n => ((Finset.measurable_fun_sum _ fun j _ =>
    (measurable_sectionInnovation μ S.rank S.draw (ha n j) n j).mono
      ((sectionFiltration X Ω n).le (j+1)) le_rfl).div_const _).aemeasurable

/-- A fixed bounded test at one deterministic horizon, including zero. -/
theorem source_clt (hH : 0 ≤ H) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    TendstoInDistribution (Ω := DirectNoise X Ω) (m := fun _ => Prod.instMeasurableSpace)
      (fun n ζ => source π μ z F f (NestedSampling.completed n H) ζ / Real.sqrt (population n))
      atTop id (directLaw π μ) (gaussianReal 0 (variance f π + sectionVariance π z H f).toNNReal) := by
  have hs (n k : ℕ) (ζ : DirectNoise X Ω n) :
      source π μ z F f k ζ = source π μ z F f 0 ζ +
        ∑ j ∈ Finset.range k, sectionInnovation μ z F f j ζ := by
    induction k with
    | zero => simp
    | succ k ih => rw [source_succ,ih,Finset.sum_range_succ,add_assoc]; rfl
  have he (n : ℕ) (ζ : DirectNoise X Ω n) :
      source π μ z F f (NestedSampling.completed n H) ζ / Real.sqrt (population n) =
        sectionInitial π f n ζ + sectionNoise μ z F (fun _ _ => f) H n ζ := by
    rw [hs,add_div]
    congr 1
    have hn : 0 < population n := by unfold population; positivity
    rw [sectionInitial,div_eq_iff (Real.sqrt_pos.mpr hn).ne',mul_right_comm,Real.mul_self_sqrt hn.le]
    simp only [source,recordSum,Finset.range_zero,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
      sub_zero,Slice.past,mul_sub,mul_div_cancel₀ _ hn.ne']
    rfl
  simp_rw [he]
  exact S.driving hH hf (.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb))
    _ (fun _ _ => hf) (fun _ _ => hb) (sectionVar_sum S.rank S.uniform hf hb hH)

end SectionRun
end ParticleReview.Growing
