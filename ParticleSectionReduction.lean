module

public import ParticleSectionLimit
public import ParticleSectionOverlap
public import ParticleSectionDriftWindow
public import EvidenceWithinRunConsistency

/-! # Reduction to a single deterministic horizon

The original completed total has the same limiting law at any consistent
index on the direct row. In particular, checking the centred response at
one deterministic horizon suffices for both strict searches. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Growing
open Pool Location

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f L : X → ℝ} {F : ℝ → X → Ω → X} {H C δ V : ℝ}
    {J : ∀ n, DirectNoise X Ω n → ℕ}

theorem section_deterministic (π : Measure X) (μ : Measure Ω) (hH : 0 ≤ H) :
    SectionConsistent π μ H (fun n _ => NestedSampling.completed n H) := by
  intro ε hε
  have hp : Tendsto population atTop atTop := by
    unfold population
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n => 1 / population n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hp
  apply tendsto_const_nhds.congr'
  filter_upwards [hl.eventually_lt_const hε] with n hn
  obtain ⟨ht,h⟩ := completed_time_rounding n hH
  rw [← abs_of_nonneg (sub_nonneg.mpr ht.2), abs_sub_comm] at h
  simp only [Set.ofPred_false,measureReal_empty,not_le.mpr (h.trans_lt hn)]

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

theorem total_window (hH : 0 ≤ H) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hJ : SectionConsistent π μ H J) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (directLaw π μ n).real {ζ |
      ε ≤ |sectionReport π z F f (J n ζ) ζ -
        sectionReport π z F f (NestedSampling.completed n H) ζ|}) atTop (𝓝 0) := by
  have he : 0 < ε/4 := by positivity
  have hu := (section_window π μ S.rank S.draw hH (discounted f)
    (fun _ _ => hf.const_mul _) (abs_discounted hb) J hJ _ he).add
    (S.discount_window hH hf hb hJ _ he)
  rw [add_zero] at hu
  have hp : Tendsto population atTop atTop := by
    unfold population
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n => 2 / Real.sqrt (population n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hp)
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hu
  filter_upwards [hl.eventually_lt_const he] with n hn
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ζ hz
  by_contra h'
  let P (i : ℕ) := sectionProjection π μ z F f (discounted f) i ζ
  let R (i : ℕ) := sectionReport π z F f i ζ
  let A (i : ℕ) := discountDrift μ z F f i ζ
  let j := J n ζ
  let k := NestedSampling.completed n H
  have hw : |P j - P k| < ε/4 := by
    simp only [P,sectionProjection,add_sub_add_left_eq_sub]
    exact lt_of_not_ge fun h => h' (.inl h)
  have ha : |A j - A k| < ε/4 := lt_of_not_ge fun h => h' (.inr h)
  have hc (i : ℕ) : |R i - (P i + A i)| < ε/4 :=
    (total_discount π μ z F f i ζ hb).trans_lt hn
  change ε ≤ |R j - R k| at hz
  apply (not_lt.mpr hz)
  rw [abs_lt] at hw ha ⊢
  constructor <;> linarith [abs_lt.mp (hc j), abs_lt.mp (hc k)]

theorem total_index (hH : 0 ≤ H) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hm : ∀ n, Measurable (J n)) (hJ : SectionConsistent π μ H J)
    (hd : SectionGaussian π μ (fun n ζ =>
      sectionReport π z F f (NestedSampling.completed n H) ζ) V) :
    SectionGaussian π μ (fun n ζ => sectionReport π z F f (J n ζ) ζ) V := by
  refine tendstoInDistribution_of_row_perturbation hd
    (fun n => ((measurable_row_total S.rank S.draw hf (hm n)).sub_const _).const_mul _)
    (fun n => ((measurable_row_total S.rank S.draw hf
      (J := fun _ => NestedSampling.completed n H) measurable_const).sub_const _).const_mul _) ?_
  intro ε hε
  simpa [Real.norm_eq_abs,ofReal_measureReal] using
    ENNReal.tendsto_ofReal (S.total_window hH hf hb hJ ε hε)

theorem reduce (hH : 0 ≤ H) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (G : ℝ → X → ℝ) (hg : ∀ t, Measurable (G t)) (bg : ∀ t x, |G t x| ≤ 1)
    (hC : 0 ≤ C) (hg' : ∀ s t : ℝ, ∀ x, |G s x - G t x| ≤ C * |s-t|)
    (hr : SectionResponse π μ D Q z F f G (fun n _ => NestedSampling.completed n H))
    (hm : ∀ n, Measurable (J n)) (hJ : SectionConsistent π μ H J) :
    SectionGaussian π μ (fun n ζ => sectionReport π z F f (J n ζ) ζ)
      (variance (G 0) π + curveVariance π z H G) :=
  S.total_index hH hf hb hm hJ (S.curve hH hf hb G hg bg hC hg' _
    (fun _ => measurable_const) (section_deterministic π μ hH) hr)

end SectionRun

theorem SectionStop.total_limits (stop : SectionStop π μ z F L δ H)
    (S : SectionRun π μ ν D Q z F) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hd : SectionGaussian π μ (fun n ζ =>
      sectionReport π z F f (NestedSampling.completed n H) ζ) V) :
    SectionGaussian π μ (fun n ζ => sectionReport π z F f
      (History.index z L δ n (directHistory z F n ζ)) ζ) V ∧
    ∀ b : ℕ → ℝ, (∃ c > H, ∀ᶠ n in atTop, c ≤ b n) →
      SectionGaussian π μ (fun n ζ => sectionReport π z F f
        (History.deadline z L δ (b n) n (directHistory z F n ζ)) ζ) V :=
  ⟨S.total_index stop.stop.positive.le hf hb
    (measurable_row_index S.rank S.draw stop.score δ) stop.uncapped hd,
    fun b hb' => S.total_index stop.stop.positive.le hf hb
      (fun n => measurable_row_deadline S.rank S.draw stop.score δ (b n) n) (stop.capped b hb') hd⟩

end ParticleReview.Growing
