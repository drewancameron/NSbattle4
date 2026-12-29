module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.CDF

/-! # A deterministic comparison on one half-open cutoff interval

The row law and the comparison law may differ. Subtract joint probabilities
at the two endpoints with the same historical event on both sides. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace ParticleReview.Shrinking
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ν : Measure ℝ} [IsProbabilityMeasure ν] {Q : Ω → ℝ} {E : Set Ω}
  {f : ℝ → ℝ} {a b η ε : ℝ}

/-- Error accumulated strictly below a deterministic offset. -/
def bandCellError (μ : Measure Ω) (Q : Ω → ℝ) (E : Set Ω) (ν : Measure ℝ)
    (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  μ.real ({ω | Q ω < y} ∩ E) - ∫ z in Iio y, f z ∂ν

private theorem cell_prob (hQ : Measurable Q) (hab : a ≤ b) (E : Set Ω) :
    μ.real ({ω | Q ω < b} ∩ E) - μ.real ({ω | Q ω < a} ∩ E) =
      μ.real (({ω | Q ω < b} ∩ E) \ {ω | Q ω < a}) := by
  have h : ({ω | Q ω < b} ∩ E) ∩ {ω | Q ω < a} = {ω | Q ω < a} ∩ E := by
    ext ω
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨lt_of_lt_of_le h.1 hab,h.2⟩,h.1⟩⟩
  have hm : MeasurableSet {ω | Q ω < a} := hQ measurableSet_Iio
  rw [sub_eq_iff_eq_add, ← h, measureReal_sdiff_add_inter hm]

private theorem cell_integral (hab : a ≤ b) (hf : Antitone f) (hi : Integrable f ν) :
    (∫ z in Iio b, f z ∂ν) - (∫ z in Iio a, f z ∂ν) ∈
      Icc (f b * (ν.real (Iio b) - ν.real (Iio a))) (f a * (ν.real (Iio b) - ν.real (Iio a))) := by
  have hs : Iio a ⊆ Iio b := Iio_subset_Iio hab
  have hm : MeasurableSet (Iio b \ Iio a) := measurableSet_Iio.diff measurableSet_Iio
  rw [← setIntegral_sdiff measurableSet_Iio hi.integrableOn hs,
    ← measureReal_sdiff hs measurableSet_Iio, mul_comm (f b), mul_comm (f a),
    ← smul_eq_mul, ← smul_eq_mul, ← setIntegral_const, ← setIntegral_const]
  exact ⟨setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hm
      fun _ h => hf (le_of_lt h.1),
    setIntegral_mono_on hi.integrableOn (integrable_const _).integrableOn hm
      fun _ h => hf (le_of_not_gt h.2)⟩

/-- In a cell of mass at most η, the cost is at most η times the drop of
the antitone profile, plus the two endpoint probability errors. At a tie
with the lower endpoint the upper implication still applies. -/
theorem band_cell_bracket (hQ : Measurable Q) (hab : a ≤ b)
    (hsmall : ν.real (Iio b) - ν.real (Iio a) ≤ η) (hf : Antitone f) (hi : Integrable f ν)
    (H : ℝ → Set Ω)
    (hl : ∀ ω, Q ω < b → ω ∈ H b → ω ∈ E)
    (hu : ∀ ω, a ≤ Q ω → ω ∈ E → ω ∈ H a)
    (hj : ∀ z, z = a ∨ z = b → ∀ y, y = a ∨ y = b →
      |μ.real ({ω | Q ω < y} ∩ H z) - f z * ν.real (Iio y)| < ε / 2) :
    |bandCellError μ Q E ν f b - bandCellError μ Q E ν f a| <
      η * (f a - f b) + ε := by
  have h₁ : μ.real ({ω | Q ω < b} ∩ H b) - μ.real ({ω | Q ω < a} ∩ H b) ≤
      μ.real ({ω | Q ω < b} ∩ E) - μ.real ({ω | Q ω < a} ∩ E) := by
    rw [cell_prob hQ hab,cell_prob hQ hab]
    exact measureReal_mono fun ω h => ⟨⟨h.1.1,hl ω h.1.1 h.1.2⟩,h.2⟩
  have h₂ : μ.real ({ω | Q ω < b} ∩ E) - μ.real ({ω | Q ω < a} ∩ E) ≤
      μ.real ({ω | Q ω < b} ∩ H a) - μ.real ({ω | Q ω < a} ∩ H a) := by
    rw [cell_prob hQ hab,cell_prob hQ hab]
    exact measureReal_mono fun ω h => ⟨⟨h.1.1,hu ω (le_of_not_gt h.2) h.1.2⟩,h.2⟩
  have hdrop := mul_le_mul_of_nonneg_right hsmall (sub_nonneg.mpr (hf hab))
  have hint := cell_integral hab hf hi
  unfold bandCellError
  rw [abs_lt]
  constructor
  · linarith only [h₁,hdrop,hint.2,(abs_lt.mp (hj b (.inr rfl) b (.inr rfl))).1,
      (abs_lt.mp (hj b (.inr rfl) a (.inl rfl))).2]
  · linarith only [h₂,hdrop,hint.1,(abs_lt.mp (hj a (.inl rfl) b (.inr rfl))).2,
      (abs_lt.mp (hj a (.inl rfl) a (.inl rfl))).1]

end ParticleReview.Shrinking
