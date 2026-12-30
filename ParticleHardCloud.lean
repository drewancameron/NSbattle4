module

public import ParticleHardRay
public import ParticleHardVictim
public import ParticleMenuBand

/-! # Selecting a three-label cloud with two survivors in the core

The prescribed relation between the two survivors need only hold almost
surely in the second point for each fixed first point. Integrating over
a measurable cover gives an outer mass bound without any joint
measurability hypothesis on this relation. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.Hard
open CurvedRidge

private def pack (u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : Label 1 → ℝ × ℝ :=
  ![u.1,u.2.1,u.2.2]

private theorem pack_law : MeasurePreserving pack (prior.prod (prior.prod prior))
    (Measure.pi (fun _ : Label 1 => prior)) := by
  let unpack := fun X : Label 1 → ℝ × ℝ => (X 0,X 1,X 2)
  have hp : MeasurePreserving unpack (Measure.pi (fun _ : Label 1 => prior))
      (prior.prod (prior.prod prior)) := by
    have h := ((MeasurePreserving.id prior).prod (measurePreserving_finTwoArrow prior)).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (2+1) => prior) 0)
    convert h using 1
    funext X
    change (X 0,X 1,X 2) = (X 0,X ((0 : Fin 3).succAbove 0),X ((0 : Fin 3).succAbove 1))
    rw [Fin.succAbove_zero]
    rfl
  have hm : Measurable pack := by
    refine Measurable.of_eval fun i => ?_
    change Fin 3 at i
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd.fst
    · exact measurable_snd.snd
  have hi : pack ∘ unpack = id := by
    funext X i
    change Fin 3 at i
    fin_cases i <;> rfl
  refine ⟨hm,?_⟩
  rw [← hp.map_eq,Measure.map_map hm hp.measurable,hi,Measure.map_id]

variable {P : (Label 1 → ℝ × ℝ) → Prop} {Q : (ℝ × ℝ) → (ℝ × ℝ) → Prop}
    {U : Set (ℝ × ℝ)}

/-- Choose the victim first, then a seed in the core, then the other
survivor in the core. Even U may be nonmeasurable. -/
theorem cloud_witness (hP : ∀ᵐ X ∂Measure.pi (fun _ : Label 1 => prior), P X)
    (hQ : ∀ a ∈ core, ∀ᵐ b ∂prior, Q a b) (hU : 0 < prior U) :
    ∃ X, P X ∧ X 0 ∈ U ∧ X 1 ∈ core ∧ X 2 ∈ core ∧ Q (X 1) (X 2) := by
  have hc : prior core ≠ 0 := by rw [core_mass]; norm_num
  have hp := Measure.ae_ae_of_ae_prod (pack_law.quasiMeasurePreserving.ae hP)
  obtain ⟨u,hu,hp'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hU.ne' (ae_restrict_of_ae hp)
  obtain ⟨a,ha,hp''⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hc
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hp'))
  obtain ⟨b,hb,hp₀,hq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hc
    (ae_restrict_of_ae (hp''.and (hQ a ha)))
  exact ⟨pack (u,a,b),hp₀,hu,ha,hb,hq⟩

private theorem prod_lower {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {A : Set α} {B : Set (α × β)}
    {c : ENNReal} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : ∀ᵐ a ∂μ, a ∈ A → c ≤ ν (Prod.mk a ⁻¹' B)) : μ A * c ≤ (μ.prod ν) B := by
  rw [Measure.prod_apply hB,mul_comm,← setLIntegral_const,← lintegral_indicator hA]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with a ha
  by_cases hm : a ∈ A
  · rw [indicator_of_mem hm]
    exact ha hm
  rw [indicator_of_notMem hm]
  exact zero_le

/-- A lower bound on the outer probability of satisfying all constraints.
The bound survives intersection with any full-measure property P. -/
theorem cloud_mass (hP : ∀ᵐ X ∂Measure.pi (fun _ : Label 1 => prior), P X)
    (hQ : ∀ a ∈ core, ∀ᵐ b ∂prior, Q a b) (hU : MeasurableSet U) :
    prior U * (prior core * prior core) ≤ (Measure.pi (fun _ : Label 1 => prior))
      {X | P X ∧ X 0 ∈ U ∧ X 1 ∈ core ∧ X 2 ∈ core ∧ Q (X 1) (X 2)} := by
  let μ := Measure.pi (fun _ : Label 1 => prior)
  let E := {X | P X ∧ X 0 ∈ U ∧ X 1 ∈ core ∧ X 2 ∈ core ∧ Q (X 1) (X 2)}
  have hm := measurableSet_toMeasurable μ E
  have hc : MeasurableSet core := measurableSet_Ioo.prod measurableSet_Ioo
  change _ ≤ μ E
  rw [← measure_toMeasurable E,← pack_law.measure_preimage hm.nullMeasurableSet]
  refine prod_lower hU (pack_law.measurable hm) ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (pack_law.quasiMeasurePreserving.ae hP)] with u hu
  intro hmem
  refine prod_lower hc ((measurable_const.prodMk measurable_id) (pack_law.measurable hm)) ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hu] with a ha
  intro hcore
  refine measure_mono_ae ?_
  filter_upwards [ha,hQ a hcore] with b hb hq
  exact fun h => subset_toMeasurable μ E (show pack (u,a,b) ∈ E from ⟨hb,hmem,hcore,h,hq⟩)

end ParticleReview.Hard
