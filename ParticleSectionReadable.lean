module

public import ParticleSectionDriving
public import ParticleSectionDiscount
public import ParticleSectionLLN
public import InitialObservationCLT

/-! # Measurable readouts of a direct shared-section row

The discounted total, its compensating drift and both strict searches
are measurable functions of the direct noise, also at an event index
chosen measurably from the same noise. The initial fluctuation and the
innovation sum at a deterministic horizon are measurable for the full
product sigma field. No law enters except through the event average in
the prediction. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Growing
open Pool Location

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]

/-- The accumulated drift at a measurable random event index. -/
theorem measurable_discountDrift (μ : Measure Ω) [IsProbabilityMeasure μ] {z : X → ℝ}
    {F : ℝ → X → Ω → X} (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    {f : X → ℝ} (hf : Measurable f) {n : ℕ} {J : DirectNoise X Ω n → ℕ} (hJ : Measurable J) :
    Measurable (fun ζ => discountDrift μ z F f (J ζ) ζ) := by
  have hm : Measurable (Pool.directHistory z F n) := Pool.measurable_directHistory hz hF n
  have hp (i : ℕ) : Measurable (fun ζ : DirectNoise X Ω n =>
      directPrediction μ z F f (Slice.past z F i ζ).2) :=
    (measurable_directPrediction μ hz hF hf n).comp (Slice.measurable_past hz hF n i).snd
  have hl (i : ℕ) : Measurable (fun ζ : DirectNoise X Ω n =>
      History.liveMean f n i (Pool.directHistory z F n ζ)) :=
    (History.measurable_liveMean hf n i).comp hm
  have hk (j : ℕ) : Measurable (fun ζ : DirectNoise X Ω n => discountDrift μ z F f j ζ) :=
    (Finset.measurable_fun_sum _ fun i _ => ((hp i).sub (hl i)).const_mul _).div_const _
  have key (g : ℕ → DirectNoise X Ω n → ℝ) (hg : ∀ j, Measurable (g j)) :
      Measurable (fun ζ => g (J ζ) ζ) :=
    (measurable_from_prod_countable_left
      (f := fun q : DirectNoise X Ω n × ℕ => g q.2 q.1) hg).comp (measurable_id.prodMk hJ)
  exact key (fun j ζ => discountDrift μ z F f j ζ) hk

/-- The initial empirical fluctuation reads the initial cloud alone. -/
theorem measurable_sectionInitial (π : Measure X) {f : X → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (sectionInitial (Ω := Ω) π f n) := by
  unfold sectionInitial
  exact (((Finset.measurable_fun_sum _ fun i _ =>
    hf.comp ((measurable_pi_apply i).comp measurable_fst)).div_const _).sub_const _).const_mul _

/-- The scaled innovation sum through a deterministic horizon. -/
theorem measurable_sectionNoise (μ : Measure Ω) [IsProbabilityMeasure μ] {z : X → ℝ}
    {F : ℝ → X → Ω → X} (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (a : ℕ → ℕ → X → ℝ) (ha : ∀ n j, Measurable (a n j)) (H : ℝ) (n : ℕ) :
    Measurable (sectionNoise μ z F a H n) := by
  unfold sectionNoise
  exact (Finset.measurable_fun_sum _ fun j _ =>
    (measurable_sectionInnovation μ hz hF (ha n j) n j).mono
      ((sectionFiltration X Ω n).le (j+1)) le_rfl).div_const _

/-- The completed total at a measurable random event index. -/
theorem measurable_row_total {z : X → ℝ} {F : ℝ → X → Ω → X} (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    {f : X → ℝ} (hf : Measurable f) {n : ℕ} {J : DirectNoise X Ω n → ℕ} (hJ : Measurable J) :
    Measurable (fun ζ => History.total z f n (J ζ) (directHistory z F n ζ)) :=
  (measurable_from_prod_countable_left
    (f := fun q : DirectNoise X Ω n × ℕ => History.total z f n q.2 (directHistory z F n q.1))
    fun k => (History.measurable_total hz hf n k).comp
      (Pool.measurable_directHistory hz hF n)).comp (measurable_id.prodMk hJ)

/-- The first strict hit after at least one replacement, zero on a miss. -/
theorem measurable_row_index {z : X → ℝ} {F : ℝ → X → Ω → X} (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    {L : X → ℝ} (hL : Measurable L) (δ : ℝ) (n : ℕ) :
    Measurable (fun ζ : DirectNoise X Ω n => History.index z L δ n (directHistory z F n ζ)) :=
  (History.measurable_index hz hL δ n).comp (Pool.measurable_directHistory hz hF n)

/-- The finite search, reporting the deadline itself on a miss. -/
theorem measurable_row_deadline {z : X → ℝ} {F : ℝ → X → Ω → X} (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    {L : X → ℝ} (hL : Measurable L) (δ b : ℝ) (n : ℕ) :
    Measurable (fun ζ : DirectNoise X Ω n =>
      History.deadline z L δ b n (directHistory z F n ζ)) :=
  (History.measurable_deadline hz hL δ b n).comp (Pool.measurable_directHistory hz hF n)

end ParticleReview.Growing
