module

public import ParticleSectionWindow
public import ParticleSectionDriving
public import InitialObservationCLT

/-! # Gaussian limits at consistent row indices

The variance sum is evaluated at the deterministic horizon. The random
endpoint may use the entire direct row, since the window estimate controls
all endpoints in a neighbourhood of that horizon simultaneously.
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

theorem measurable_innovation_index (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hz : Measurable z) (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (a : ℕ → ℕ → X → ℝ) (ha : ∀ n j, Measurable (a n j))
    {n : ℕ} {J : DirectNoise X Ω n → ℕ} (hm : Measurable J) :
    Measurable (fun ζ => (∑ j ∈ Finset.range (J ζ), sectionInnovation μ z F (a n j) j ζ) /
      Real.sqrt (population n)) := by
  refine Measurable.div_const ((measurable_from_prod_countable_left
    (f := fun q : DirectNoise X Ω n × ℕ =>
      ∑ j ∈ Finset.range q.2, sectionInnovation μ z F (a n j) j q.1) ?_).comp
      (measurable_id.prodMk hm)) _
  exact fun k => Finset.measurable_fun_sum (Finset.range k) fun j _ =>
    (measurable_sectionInnovation μ hz hF (ha n j) n j).mono
      ((sectionFiltration X Ω n).le (j+1)) le_rfl

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

theorem driving_index (hH : 0 ≤ H) (hg : Measurable g) (bg : MemLp g 2 π)
    (a : ℕ → ℕ → X → ℝ) (ha : ∀ n j, Measurable (a n j))
    (ba : ∀ n j x, |a n j x| ≤ 1)
    (hs : Tendsto (fun n => (∑ j ∈ Finset.range (NestedSampling.completed n H),
      sectionVar π z n j (a n j)) / population n) atTop (𝓝 V))
    (J : ∀ n, DirectNoise X Ω n → ℕ) (hm : ∀ n, Measurable (J n))
    (hJ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (directLaw π μ n).real
      {ζ | ε ≤ |(J n ζ:ℝ) / population n - H|}) atTop (𝓝 0)) :
    TendstoInDistribution (Ω := DirectNoise X Ω) (m := fun _ => Prod.instMeasurableSpace)
      (fun n ζ => sectionInitial π g n ζ +
        (∑ j ∈ Finset.range (J n ζ), sectionInnovation μ z F (a n j) j ζ) /
          Real.sqrt (population n)) atTop id (directLaw π μ)
      (gaussianReal 0 (variance g π + V).toNNReal) := by
  have hi (n) : Measurable (sectionInitial (Ω := Ω) π g n) :=
    (((Finset.measurable_fun_sum _ fun i _ =>
      hg.comp ((measurable_pi_apply i).comp measurable_fst)).div_const _).sub_const _).const_mul _
  refine tendstoInDistribution_of_row_perturbation (S.driving hH hg bg a ha ba hs)
    (fun n => (hi n).add (measurable_innovation_index μ S.rank S.draw a ha (hm n)))
    (fun n => (hi n).add (measurable_innovation_index μ S.rank S.draw a ha
      (J := fun _ => NestedSampling.completed n H) measurable_const)) ?_
  intro ε hε
  simpa [sectionNoise,add_sub_add_left_eq_sub,Real.norm_eq_abs,ofReal_measureReal,
    ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (section_window π μ S.rank S.draw
      hH a ha ba J hJ ε hε)

theorem source_index (hH : 0 ≤ H) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (J : ∀ n, DirectNoise X Ω n → ℕ) (hm : ∀ n, Measurable (J n))
    (hJ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (directLaw π μ n).real
      {ζ | ε ≤ |(J n ζ:ℝ) / population n - H|}) atTop (𝓝 0)) :
    TendstoInDistribution (Ω := DirectNoise X Ω) (m := fun _ => Prod.instMeasurableSpace)
      (fun n ζ => source π μ z F f (J n ζ) ζ / Real.sqrt (population n))
      atTop id (directLaw π μ) (gaussianReal 0 (variance f π + sectionVariance π z H f).toNNReal) := by
  have he (n k : ℕ) (ζ : DirectNoise X Ω n) :
      source π μ z F f k ζ / Real.sqrt (population n) = sectionInitial π f n ζ +
        (∑ j ∈ Finset.range k, sectionInnovation μ z F f j ζ) / Real.sqrt (population n) := by
    induction k with
    | zero =>
      have hn : 0 < population n := by unfold population; positivity
      rw [Finset.range_zero,Finset.sum_empty,zero_div,add_zero,sectionInitial,
        div_eq_iff (Real.sqrt_pos.mpr hn).ne',mul_right_comm,Real.mul_self_sqrt hn.le]
      simp only [source,recordSum,Finset.range_zero,Finset.univ_eq_empty,Finset.sum_empty,
        add_zero,sub_zero,Slice.past,mul_sub,mul_div_cancel₀ _ hn.ne']
      rfl
    | succ k ih =>
      rw [source_succ,add_div,ih,Finset.sum_range_succ,add_div,add_assoc]
      rfl
  simp_rw [he]
  exact S.driving_index hH hf (.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb))
    (fun _ _ => f) (fun _ _ => hf) (fun _ _ => hb)
    (sectionVar_sum S.rank S.uniform hf hb hH) J hm hJ

end SectionRun
end ParticleReview.Growing
