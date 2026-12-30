module

public import ParticleAdaptiveRandomEncode

/-! # The zero set of a nonnegative score on the smooth plane rows

For a random encoding of a target prior `π` with a nonnegative measurable
score `L`, the encoded states of positive score are, up to a prior-null set of
smooth points, exactly the strict mass cut at the positive-support mass
`π {y | 0 < L y}`. The exceptional points lie in the conull complement of the
good set or on the single mass shell at that level, which is null because the
smooth mass is uniform. A point of the good set on that shell can have
positive score, when the score level is null and no positive score lies below
it, so the statement is almost sure and not pointwise on the good set.

A bounded measurable nonnegative score with positive support mass has
positive evidence. Nothing here concerns an adaptive row, a proposal, or the
event that a finite cloud meets the positive set. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.Conull

variable {d : ℕ} {E : Type*} [MeasurableSpace E]

/-- The strict upper tail at level zero is the real mass of the positive set. -/
theorem above_zero_eq (π : Measure E) (L : E → ℝ) :
    RandomRank.above π L 0 = (π {y | 0 < L y}).toReal := rfl

omit [MeasurableSpace E] in
/-- The support of a nonnegative score is its positive set. -/
theorem support_eq_positive {L : E → ℝ} (h0 : ∀ x, 0 ≤ L x) :
    Function.support L = {y | 0 < L y} := by
  ext y
  exact ⟨fun hy => lt_of_le_of_ne (h0 y) (Ne.symm hy), fun hy => ne_of_gt hy⟩

/-- A bounded measurable nonnegative score whose positive set has positive
mass has positive integral. -/
theorem integral_pos_of_positive_mass (π : Measure E) [IsFiniteMeasure π] {L : E → ℝ}
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) {B : ℝ} (hB : ∀ x, L x ≤ B)
    (hp : 0 < π {y | 0 < L y}) : 0 < ∫ x, L x ∂π := by
  have hi : Integrable L π :=
    Integrable.of_bound hL.aestronglyMeasurable B (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
      exact hB x)
  rw [integral_pos_iff_support_of_nonneg (fun x => h0 x) hi, support_eq_positive h0]
  exact hp

/-- The same conclusion from positivity of the real support mass. -/
theorem integral_pos_of_positive_real_mass (π : Measure E) [IsFiniteMeasure π] {L : E → ℝ}
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) {B : ℝ} (hB : ∀ x, L x ≤ B)
    (hp : 0 < (π {y | 0 < L y}).toReal) : 0 < ∫ x, L x ∂π :=
  integral_pos_of_positive_mass π hL h0 hB (ENNReal.toReal_pos_iff.mp hp).1

/-- Each mass shell of the smooth model is prior-null. -/
theorem mass_ae_ne_level (M : Model d) (a : ℝ) : ∀ᵐ x ∂M.prior, M.mass x ≠ a := by
  have hz : M.prior (M.mass ⁻¹' {a}) = 0 := by
    rw [← Measure.map_apply M.measurable_mass (measurableSet_singleton a), M.map_mass]
    exact measure_singleton _
  simp only [ae_iff, not_not]
  exact hz

namespace RandomEncoding
variable {M : Model d} {π : Measure E} [IsProbabilityMeasure π] {L : E → ℝ}
  {encode : Point d → E × ℝ} {G : Set (Point d)}

/-- On the good set a positive score has mass at most the positive-support
mass. Equality is possible on a null score level. -/
theorem mass_le_of_positive (h : RandomEncoding M π L encode G) {x : Point d} (hx : x ∈ G)
    (hp : 0 < L (encode x).1) : M.mass x ≤ (π {y | 0 < L y}).toReal := by
  have hb := RandomRank.rank_bounds π h.measurable_score (encode x)
    (Ioo_subset_Icc_self (h.coordinate_mem x hx))
  rw [h.rank_eq x hx] at hb
  exact hb.2.trans (RandomRank.atLeast_le_above π L hp)

/-- On the good set a zero score has mass at least the positive-support mass. -/
theorem mass_ge_of_zero (h : RandomEncoding M π L encode G) {x : Point d} (hx : x ∈ G)
    (hz : L (encode x).1 = 0) : (π {y | 0 < L y}).toReal ≤ M.mass x := by
  have hb := RandomRank.rank_bounds π h.measurable_score (encode x)
    (Ioo_subset_Icc_self (h.coordinate_mem x hx))
  rw [h.rank_eq x hx, hz] at hb
  exact hb.1

/-- For a nonnegative score, prior-almost every smooth point carries a state
of positive score exactly when its mass is strictly below the mass of the
positive set. Score atoms, a zero plateau included, are allowed. -/
theorem positive_iff_mass (h : RandomEncoding M π L encode G) (h0 : ∀ x, 0 ≤ L x) :
    ∀ᵐ x ∂M.prior, 0 < L (encode x).1 ↔ M.mass x < (π {y | 0 < L y}).toReal := by
  filter_upwards [h.ae_good, mass_ae_ne_level M (π {y | 0 < L y}).toReal] with x hx hn
  constructor
  · intro hp
    exact lt_of_le_of_ne (h.mass_le_of_positive hx hp) hn
  · intro hlt
    by_contra hp
    exact hlt.not_ge (h.mass_ge_of_zero hx (le_antisymm (not_lt.mp hp) (h0 _)))

/-- The complementary form: the zero plateau is the closed upper mass cut. -/
theorem zero_iff_mass (h : RandomEncoding M π L encode G) (h0 : ∀ x, 0 ≤ L x) :
    ∀ᵐ x ∂M.prior, L (encode x).1 = 0 ↔ (π {y | 0 < L y}).toReal ≤ M.mass x := by
  filter_upwards [h.positive_iff_mass h0] with x hx
  rw [← not_lt, ← hx, not_lt]
  exact ⟨fun hz => hz.le, fun hz => le_antisymm hz (h0 _)⟩

/-- The positive set of the encoded score and the strict mass cut agree up to
a prior-null set. -/
theorem positive_ae_eq_cut (h : RandomEncoding M π L encode G) (h0 : ∀ x, 0 ≤ L x) :
    {x | 0 < L (encode x).1} =ᵐ[M.prior] {x | M.mass x < (π {y | 0 < L y}).toReal} := by
  filter_upwards [h.positive_iff_mass h0] with x hx
  exact propext hx

/-- The pulled-back score has positive prior integral when the target score
is bounded, nonnegative and positive on a set of positive mass. -/
theorem integral_state_pos (h : RandomEncoding M π L encode G) (h0 : ∀ x, 0 ≤ L x) {B : ℝ}
    (hB : ∀ x, L x ≤ B) (hp : 0 < π {y | 0 < L y}) :
    0 < ∫ x, L (encode x).1 ∂M.prior := by
  have he := h.integral_comp h.measurable_score
  simp only [Function.comp_apply] at he
  rw [he]
  exact integral_pos_of_positive_mass π h.measurable_score h0 hB hp

end RandomEncoding

end ParticleReview.Conull
