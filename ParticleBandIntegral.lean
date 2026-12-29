module

public import ParticleBandCell
public import ParticleBandGrid

/-! # Uniform integration of historical miss probabilities

The events can be dependent on the cutoff. Only the joint estimates at
fixed pairs of offsets are needed. The antitone profile can change
arbitrarily with both the target and the row. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace ParticleReview.Shrinking

private theorem profile_integrable {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → ℝ}
    (hf : Antitone f) (hb : ∀ y, f y ∈ Icc (0:ℝ) 1) : Integrable f ν := by
  refine (integrable_const (1:ℝ)).mono' hf.measurable.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (hb y).1]
  exact (hb y).2

private theorem profile_tail {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → ℝ}
    (hf : Antitone f) (hb : ∀ y, f y ∈ Icc (0:ℝ) 1) {S : Set ℝ} (hs : MeasurableSet S) :
    (∫ y in S, f y ∂ν) ∈ Icc 0 (ν.real S) := by
  refine ⟨setIntegral_nonneg hs (fun y _ => (hb y).1),?_⟩
  have h := setIntegral_mono_on (profile_integrable (ν := ν) hf hb).integrableOn
    (integrable_const (1:ℝ)).integrableOn hs (fun y _ => (hb y).2)
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using h

private theorem cell_to_full {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {Q : Ω → ℝ} {E : Set Ω} {a b η : ℝ} {f : ℝ → ℝ} (hQ : Measurable Q)
    (hf : Antitone f) (hb : ∀ y, f y ∈ Icc (0:ℝ) 1)
    (hla : ν.real (Iio a) < η) (hub : 1 - ν.real (Iio b) < η)
    (hlo : μ.real {ω | Q ω < a} < 2*η) (hup : 1 - μ.real {ω | Q ω < b} < 2*η)
    (hmid : |bandCellError μ Q E ν f b - bandCellError μ Q E ν f a| <
      η * (f a - f b) + η) :
    |μ.real E - ∫ y, f y ∂ν| < 6*η := by
  have hη := lt_of_le_of_lt measureReal_nonneg hla
  have hdrop := mul_le_mul_of_nonneg_left (show f a - f b ≤ 1 by
    linarith only [(hb a).2,(hb b).1]) hη.le
  have h₁ : |bandCellError μ Q E ν f a| < 2*η := by
    have h := profile_tail (ν := ν) hf hb (measurableSet_Iio (a := a))
    have h' : μ.real ({ω | Q ω < a} ∩ E) < 2*η :=
      lt_of_le_of_lt (measureReal_mono inter_subset_left) hlo
    unfold bandCellError
    rw [abs_lt]
    exact ⟨by linarith only [hη,hla,h.2,
        (show 0 ≤ μ.real ({ω | Q ω < a} ∩ E) from measureReal_nonneg)],
      by linarith only [h.1,h']⟩
  have h₂ : |(μ.real E - ∫ y, f y ∂ν) - bandCellError μ Q E ν f b| < 2*η := by
    have hm : MeasurableSet {ω | Q ω < b} := hQ measurableSet_Iio
    have h := profile_tail (ν := ν) hf hb (measurableSet_Iio (a := b)).compl
    have h' : μ.real (E \ {ω | Q ω < b}) < 2*η :=
      (measureReal_mono (show E \ {ω | Q ω < b} ⊆ {ω | Q ω < b}ᶜ from
        fun _ h => h.2)).trans_lt (by rw [probReal_compl_eq_one_sub hm]; exact hup)
    have hp := measureReal_inter_add_sdiff (μ := μ) (s := E) hm
    rw [inter_comm] at hp
    rw [probReal_compl_eq_one_sub measurableSet_Iio, compl_eq_univ_sdiff,
      setIntegral_sdiff measurableSet_Iio (profile_integrable hf hb).integrableOn (subset_univ _),
      setIntegral_univ] at h
    unfold bandCellError
    rw [abs_lt]
    exact ⟨by linarith only [h.2,hη,hub,hp,
        (show 0 ≤ μ.real (E \ {ω | Q ω < b}) from measureReal_nonneg)],
      by linarith only [hp,h.1,h']⟩
  rw [abs_lt] at h₁ h₂ hmid ⊢
  constructor <;> linarith only [h₁,h₂,hmid,hdrop]

/-- Uniform approximation for a family of events bracketed by the
historical events at lower and upper deterministic offsets. -/
theorem band_integral_transfer {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {Q : ∀ n, Ω n → ℝ} {α : Type*} (ok : α → Prop)
    (E : ∀ n, α → Set (Ω n)) (H : ∀ n, α → ℝ → Set (Ω n)) (f : ℕ → α → ℝ → ℝ)
    (hQ : ∀ n, Measurable (Q n))
    (hcdf : ∀ a, Tendsto (fun n => (μ n).real {ω | Q n ω < a}) atTop (𝓝 (ν.real (Iio a))))
    (hf : ∀ᶠ n in atTop, ∀ A, ok A → Antitone (f n A) ∧ ∀ y, f n A y ∈ Icc (0:ℝ) 1)
    (hl : ∀ n A y ω, Q n ω < y → ω ∈ H n A y → ω ∈ E n A)
    (hu : ∀ n A y ω, y ≤ Q n ω → ω ∈ E n A → ω ∈ H n A y)
    (hj : ∀ z y ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ A, ok A →
      |(μ n).real ({ω | Q n ω < y} ∩ H n A z) - f n A z * ν.real (Iio y)| < ε)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ A, ok A → |(μ n).real (E n A) - ∫ y, f n A y ∂ν| < ε := by
  let η := ε / 6
  have hη : 0 < η := by unfold η; positivity
  let e := fun n A => bandCellError (μ n) (Q n) (E n A) ν (f n A)
  have hcell : ∀ a b : ℝ, a ≤ b → ν.real (Iio b) - ν.real (Iio a) ≤ η →
      ∀ θ : ℝ, 0 < θ → ∀ᶠ n in atTop, ∀ A, ok A →
        |e n A b - e n A a| < η * (f n A a - f n A b) + θ := by
    intro a b hab hsmall θ hθ
    filter_upwards [hf,hj a a _ (half_pos hθ),hj a b _ (half_pos hθ),
      hj b a _ (half_pos hθ),hj b b _ (half_pos hθ)] with n hr haa hab' hba hbb A hA
    obtain ⟨hm,hb⟩ := hr A hA
    refine band_cell_bracket (hQ n) hab hsmall hm (profile_integrable hm hb)
      (H n A) (hl n A b) (hu n A a) ?_
    rintro _ (rfl|rfl) _ (rfl|rfl)
    · exact haa A hA
    · exact hab' A hA
    · exact hba A hA
    · exact hbb A hA
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot ν).eventually_lt_const hη).exists
  obtain ⟨b,hb,hba⟩ := (((tendsto_cdf_atTop ν).eventually_const_lt
    (show 1 - η < 1 by linarith only [hη])).and (eventually_ge_atTop a)).exists
  rw [← band_Iio_cdf] at ha hb
  filter_upwards [hf, band_grid_sum ok e f hη hcell a b hba η hη,
    (hcdf a).eventually_lt_const (show ν.real (Iio a) < 2*η by linarith only [ha,hη]),
    (hcdf b).eventually_const_lt (show 1 - 2*η < ν.real (Iio b) by linarith only [hb,hη])]
    with n hr hmid hlo hup A hA
  obtain ⟨hm,hr'⟩ := hr A hA
  exact lt_of_lt_of_eq (cell_to_full (hQ n) hm hr' ha (by linarith only [hb]) hlo
    (by linarith only [hup]) (hmid A hA)) (by unfold η; ring)

end ParticleReview.Shrinking
