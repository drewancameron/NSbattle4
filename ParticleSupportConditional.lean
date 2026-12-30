module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Evidence as positive mass times conditional evidence

For a nonnegative score with structural zeros, the prior conditioned on the
strictly positive region carries a strictly positive patched score. The
evidence factors as the prior mass of the positive region times the
conditional mean of the patched score. The patched score satisfies the
pointwise positivity, measurability and boundedness hypotheses of
`stoppedScoreCLT` on the original state space, so no subtype is needed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace ParticleReview.RandomRank

variable {E : Type*}

/-- The region where the score is strictly positive. -/
def positiveSet (L : E → ℝ) : Set E := {x | 0 < L x}

/-- The score on its positive region, patched by one elsewhere. -/
def positiveScore (L : E → ℝ) (x : E) : ℝ := if 0 < L x then L x else 1

theorem positiveScore_pos (L : E → ℝ) (x : E) : 0 < positiveScore L x := by
  unfold positiveScore
  split_ifs with h
  · exact h
  · exact one_pos

theorem positiveScore_bounded {L : E → ℝ} (hb : ∃ C : ℝ, ∀ x, |L x| ≤ C) :
    ∃ C : ℝ, ∀ x, |positiveScore L x| ≤ C := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨max C 1, fun x => ?_⟩
  unfold positiveScore
  split_ifs with h
  · exact (hC x).trans (le_max_left _ _)
  · simp

theorem positiveScore_le {L : E → ℝ} {C : ℝ} (hC : ∀ x, L x ≤ C) (x : E) :
    positiveScore L x ≤ max C 1 := by
  unfold positiveScore
  split_ifs with h
  · exact (hC x).trans (le_max_left _ _)
  · exact le_max_right _ _

theorem positiveScore_of_pos {L : E → ℝ} {x : E} (h : 0 < L x) :
    positiveScore L x = L x := by
  simp [positiveScore, h]

/-- A strictly positive score is unchanged by the patch. -/
theorem positiveScore_eq_self {L : E → ℝ} (hp : ∀ x, 0 < L x) : positiveScore L = L :=
  funext fun x => positiveScore_of_pos (hp x)

variable [MeasurableSpace E]

/-- The prior conditioned on the strictly positive region of the score. -/
def positivePrior (π : Measure E) (L : E → ℝ) : Measure E := π[|positiveSet L]

theorem measurableSet_positiveSet {L : E → ℝ} (hL : Measurable L) :
    MeasurableSet (positiveSet L) :=
  measurableSet_lt measurable_const hL

theorem positivePrior_eq (π : Measure E) (L : E → ℝ) :
    positivePrior π L = (π {x | 0 < L x})⁻¹ • π.restrict {x | 0 < L x} := rfl

theorem positivePrior_probability (π : Measure E) [IsProbabilityMeasure π] {L : E → ℝ}
    (hm : 0 < (π {x | 0 < L x}).toReal) : IsProbabilityMeasure (positivePrior π L) :=
  cond_isProbabilityMeasure (ENNReal.toReal_pos_iff.mp hm).1.ne'

/-- The conditional prior charges only the positive region. -/
theorem positivePrior_compl (π : Measure E) {L : E → ℝ} (hL : Measurable L) :
    positivePrior π L {x | ¬ 0 < L x} = 0 := by
  have hS := measurableSet_positiveSet hL
  have hc : {x | ¬ 0 < L x} = (positiveSet L)ᶜ := rfl
  rw [positivePrior, hc, cond_apply hS, Set.inter_compl_self, measure_empty, mul_zero]

theorem positiveScore_measurable {L : E → ℝ} (hL : Measurable L) :
    Measurable (positiveScore L) :=
  Measurable.ite (measurableSet_positiveSet hL) hL measurable_const

/-- Under the conditional prior the patched score is the original score. -/
theorem positiveScore_ae_eq (π : Measure E) {L : E → ℝ} (hL : Measurable L) :
    positiveScore L =ᵐ[positivePrior π L] L := by
  have h := positivePrior_compl π hL
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with x hx
  exact positiveScore_of_pos (not_not.mp hx)

/-- The integral of a nonnegative score lives on its positive region. -/
theorem integral_eq_setIntegral_positive (π : Measure E) {L : E → ℝ} (hL : Measurable L)
    (h0 : ∀ x, 0 ≤ L x) : ∫ x, L x ∂π = ∫ x in {x | 0 < L x}, L x ∂π := by
  have hS : MeasurableSet {x | 0 < L x} := measurableSet_positiveSet hL
  rw [← integral_indicator hS]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases h : 0 < L x
  · exact (Set.indicator_of_mem (s := {x | 0 < L x}) h L).symm
  · rw [Set.indicator_of_notMem (s := {x | 0 < L x}) h L]
    exact le_antisymm (not_lt.mp h) (h0 x)

/-- **Conditional evidence identity.** The evidence is the prior mass of the
positive region times the mean of the patched score under the conditional
prior. The statement holds for every finite prior, with both sides zero when
the positive region is null. -/
theorem supportEvidence_eq (π : Measure E) [IsFiniteMeasure π] {L : E → ℝ}
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) :
    ∫ x, L x ∂π =
      (π {x | 0 < L x}).toReal * ∫ x, positiveScore L x ∂positivePrior π L := by
  have hS : MeasurableSet {x | 0 < L x} := measurableSet_positiveSet hL
  have hset : ∫ x in {x | 0 < L x}, positiveScore L x ∂π = ∫ x in {x | 0 < L x}, L x ∂π :=
    setIntegral_congr_fun hS fun x hx => positiveScore_of_pos hx
  rw [integral_eq_setIntegral_positive π hL h0, positivePrior_eq, integral_smul_measure,
    hset, smul_eq_mul, ← mul_assoc, ENNReal.toReal_inv]
  by_cases hm : (π {x | 0 < L x}).toReal = 0
  · have hz : π {x | 0 < L x} = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hm |>.resolve_right (measure_ne_top π _)
    rw [Measure.restrict_eq_zero.mpr hz, integral_zero_measure, mul_zero]
  · rw [mul_inv_cancel₀ hm, one_mul]

/-- The bounded form matching the hypotheses of the stopped score theorem. -/
theorem supportEvidence_eq_of_bounded (π : Measure E) [IsProbabilityMeasure π] {L : E → ℝ}
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (_hb : ∃ C : ℝ, ∀ x, |L x| ≤ C) :
    ∫ x, L x ∂π =
      (π {x | 0 < L x}).toReal * ∫ x, positiveScore L x ∂positivePrior π L :=
  supportEvidence_eq π hL h0

/-- The conditional evidence is the evidence divided by the positive mass. -/
theorem positiveScore_integral (π : Measure E) [IsFiniteMeasure π] {L : E → ℝ}
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hm : 0 < (π {x | 0 < L x}).toReal) :
    ∫ x, positiveScore L x ∂positivePrior π L = (∫ x, L x ∂π) / (π {x | 0 < L x}).toReal := by
  rw [supportEvidence_eq π hL h0, mul_div_cancel_left₀ _ hm.ne']

/-- The conditional evidence is strictly positive. -/
theorem positiveScore_integral_pos (π : Measure E) [IsProbabilityMeasure π] {L : E → ℝ}
    (hL : Measurable L) (hb : ∃ C : ℝ, ∀ x, |L x| ≤ C)
    (hm : 0 < (π {x | 0 < L x}).toReal) :
    0 < ∫ x, positiveScore L x ∂positivePrior π L := by
  have := positivePrior_probability π hm
  obtain ⟨C, hC⟩ := positiveScore_bounded hb
  have hi : Integrable (positiveScore L) (positivePrior π L) :=
    Integrable.of_bound (positiveScore_measurable hL).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)
  refine (integral_pos_iff_support_of_nonneg (fun x => (positiveScore_pos L x).le) hi).mpr ?_
  have hs : Function.support (positiveScore L) = Set.univ :=
    Set.eq_univ_of_forall fun x => (positiveScore_pos L x).ne'
  rw [hs, measure_univ]
  exact one_pos

/-- A positive evidence forces a positive region of positive mass. -/
theorem positiveMass_pos (π : Measure E) [IsFiniteMeasure π] {L : E → ℝ}
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hz : 0 < ∫ x, L x ∂π) :
    0 < (π {x | 0 < L x}).toReal := by
  refine lt_of_le_of_ne ENNReal.toReal_nonneg fun h => ?_
  rw [supportEvidence_eq π hL h0, ← h, zero_mul] at hz
  exact lt_irrefl _ hz

end ParticleReview.RandomRank
