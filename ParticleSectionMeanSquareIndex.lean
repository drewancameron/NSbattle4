module

public import ParticleSectionResponse

/-! # Index and denominator errors at the second-moment scale

At every fixed accuracy the probability of an index error, multiplied
by the population, tends to zero. On the same scale a random-index
denominator is controlled by a uniform total estimate up to one larger
fixed horizon.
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
    {z L : X → ℝ} {F : ℝ → X → Ω → X} {H δ : ℝ}
    {J : ∀ n, DirectNoise X Ω n → ℕ}

def SectionFast (π : Measure X) (μ : Measure Ω) (H : ℝ)
    (J : ∀ n, DirectNoise X Ω n → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => population n * (directLaw π μ n).real
    {ζ | ε ≤ |(J n ζ : ℝ) / population n - H|}) atTop (𝓝 0)

omit [IsProbabilityMeasure π] [IsProbabilityMeasure μ] in
theorem SectionFast.consistent (hJ : SectionFast π μ H J) : SectionConsistent π μ H J := by
  intro ε he
  exact squeeze_zero (fun _ => measureReal_nonneg) (fun n =>
    le_mul_of_one_le_left measureReal_nonneg (by unfold population; linarith)) (hJ ε he)

theorem SectionFast.beyond (hJ : SectionFast π μ H J) {t : ℝ} (ht : H < t) :
    Tendsto (fun n => population n * (directLaw π μ n).real
      {ζ | NestedSampling.completed n t < J n ζ}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => mul_nonneg (by unfold population; positivity) measureReal_nonneg)
    (fun n => mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by unfold population; positivity))
    (hJ (t - H) (sub_pos.mpr ht))
  intro ζ hζ
  have hn : 0 < population n := by unfold population; positivity
  have h : t < (J n ζ : ℝ) / population n :=
    (lt_div_iff₀' hn).mpr (Nat.lt_of_floor_lt hζ)
  exact (sub_le_sub h.le le_rfl).trans (le_abs_self _)

theorem section_fast_deterministic (π : Measure X) (μ : Measure Ω) (hH : 0 ≤ H) :
    SectionFast π μ H (fun n _ => NestedSampling.completed n H) := by
  intro ε he
  have hp : Tendsto population atTop atTop := by
    unfold population
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n => 1 / population n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hp
  apply tendsto_const_nhds.congr'
  filter_upwards [hl.eventually_lt_const he] with n hn
  obtain ⟨ht,h⟩ := completed_time_rounding n hH
  rw [← abs_of_nonneg (sub_nonneg.mpr ht.2), abs_sub_comm] at h
  simp only [Set.ofPred_false,measureReal_empty,not_le.mpr (h.trans_lt hn),mul_zero]

theorem SectionStop.fast (stop : SectionStop π μ z F L δ H) :
    SectionFast π μ H (fun n ζ => History.index z L δ n (directHistory z F n ζ)) := by
  intro ε he
  simpa only [pow_one,Set.preimage_ofPred_eq] using stop.index he 1

theorem SectionStop.fast_deadline (stop : SectionStop π μ z F L δ H) (b : ℕ → ℝ)
    (hb : ∃ c > H, ∀ᶠ n in atTop, c ≤ b n) :
    SectionFast π μ H (fun n ζ => History.deadline z L δ (b n) n (directHistory z F n ζ)) := by
  intro ε he
  simpa only [pow_one,Set.preimage_ofPred_eq] using stop.capped_small b hb he 1

theorem SectionRun.denominator_fast (S : SectionRun π μ ν D Q z F)
    (hL : Measurable L) (bL : ∃ C : ℝ, ∀ x, |L x| ≤ C)
    {J : ∀ n, DirectNoise X Ω n → ℕ} (hJ : SectionFast π μ H J) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => population n * (directLaw π μ n).real {ζ |
      ε ≤ |History.total z L n (J n ζ) (directHistory z F n ζ) - ∫ x, L x ∂π|})
      atTop (𝓝 0) := by
  have ht := S.totals hL bL (show 0 ≤ |H|+1 by positivity) he 1
  simp only [pow_one] at ht
  have hu := (hJ.beyond ((le_abs_self H).trans_lt (lt_add_one _))).add ht
  rw [zero_add] at hu
  refine squeeze_zero (fun _ => mul_nonneg (by unfold population; positivity) measureReal_nonneg)
    (fun n => ?_) hu
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ((measureReal_mono ?_).trans (measureReal_union_le _ _))
    (by unfold population; positivity)
  intro ζ hζ
  rcases lt_or_ge (NestedSampling.completed n (|H|+1)) (J n ζ) with h|h
  · exact .inl h
  exact .inr ⟨J n ζ,h,hζ⟩

end ParticleReview.Growing
