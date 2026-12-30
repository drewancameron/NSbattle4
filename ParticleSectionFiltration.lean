module

public import ParticleSectionNoise
public import Mathlib.Probability.Process.Filtration

/-! # Completed direct events

The initial cloud is visible at time zero. At time j the fresh order,
survivor slot and birth draw for event j+1 have yet to be revealed.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Growing
open Pool

def sectionHistory (X Ω : Type) (n j : ℕ) (ζ : DirectNoise X Ω n) :
    (Label n → X) × (Fin j → DirectEvent Ω n) := (ζ.1,fun i => ζ.2 i)

def sectionFiltration (X Ω : Type) [MeasurableSpace X] [MeasurableSpace Ω] (n : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (DirectNoise X Ω n)) where
  seq j := MeasurableSpace.comap (sectionHistory X Ω n j) inferInstance
  mono' i j hij := MeasurableSpace.comap_le_comap_of_eq_comp
    (fun p : (Label n → X) × (Fin j → DirectEvent Ω n) =>
      (p.1,fun a : Fin i => p.2 (a.castLE hij))) (by fun_prop) rfl
  le' j := (show Measurable (sectionHistory X Ω n j) from
    measurable_fst.prodMk (Measurable.of_eval fun _ => measurable_snd.eval)).comap_le

theorem section_initial_measurable (X Ω : Type) [MeasurableSpace X] [MeasurableSpace Ω]
    (n : ℕ) : Measurable[sectionFiltration X Ω n 0] (fun ζ : DirectNoise X Ω n => ζ.1) :=
  (comap_measurable (sectionHistory X Ω n 0)).fst

theorem section_event_measurable (X Ω : Type) [MeasurableSpace X] [MeasurableSpace Ω]
    (n j : ℕ) : Measurable[sectionFiltration X Ω n (j+1)]
      (fun ζ : DirectNoise X Ω n => ζ.2 j) :=
  ((measurable_pi_apply (Fin.last j)).comp measurable_snd).comp
    (comap_measurable (sectionHistory X Ω n (j+1)))

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {z : X → ℝ} {F : ℝ → X → Ω → X}

theorem section_cloud_measurable (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2)) (n j : ℕ) :
    Measurable[sectionFiltration X Ω n j]
      (fun ζ : DirectNoise X Ω n => (Slice.past z F j ζ).2) := by
  induction j with
  | zero => exact section_initial_measurable X Ω n
  | succ j ih =>
    have hp := ih.mono ((sectionFiltration X Ω n).mono (Nat.le_succ j)) le_rfl
    exact (measurable_directUpdate hz hF n j).fst.comp
      (hp.prodMk (section_event_measurable X Ω n j))

def sectionInnovation (μ : Measure Ω) (z : X → ℝ) (F : ℝ → X → Ω → X) (f : X → ℝ)
    {n : ℕ} (j : ℕ) (ζ : DirectNoise X Ω n) :=
  f (eventBirth z F n j ζ) - directPrediction μ z F f (Slice.past z F j ζ).2

end ParticleReview.Growing
