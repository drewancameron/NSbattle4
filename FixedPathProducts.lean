module

public import Challenge
public import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Joint tightness of continuous coordinates on the same row (G3.48) -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace NestedSampling

/-- Tight marginals on a countable list give tightness in its product topology.
The coordinates can be dependent and the row spaces can vary. -/
theorem isTightMeasureSet_map_coordinates {ι : Type*} [Countable ι]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [T2Space E] [SecondCountableTopology E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (X : ∀ n, Ω n → ι → E) (hm : ∀ n i, Measurable fun ω => X n ω i)
    (ht : ∀ i, IsTightMeasureSet (range fun n => (μ n).map (fun ω => X n ω i))) :
    IsTightMeasureSet (range fun n => (μ n).map (X n)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hd, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose K hK htail using fun i =>
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (ht i) (δ i) (hd i)
  refine ⟨univ.pi K, isCompact_univ_pi hK, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Measure.map_apply (Measurable.of_eval (hm n)) (isCompact_univ_pi hK).measurableSet.compl]
  calc
    _ ≤ μ n (⋃ i, (fun ω => X n ω i) ⁻¹' (K i)ᶜ) := measure_mono (by
      intro ω hω
      simpa [mem_pi, not_forall] using hω)
    _ ≤ ∑' i, μ n ((fun ω => X n ω i) ⁻¹' (K i)ᶜ) := measure_iUnion_le _
    _ ≤ ∑' i, δ i := ENNReal.tsum_le_tsum fun i => by
      simpa only [Measure.map_apply (hm n i) (hK i).measurableSet.compl] using
        htail i _ (mem_range_self n)
    _ ≤ ε := hsum.le

/-- A continuous function of an already tight tuple of row variables has tight laws. -/
theorem isTightMeasureSet_map_continuous_comp {A B : Type*} [TopologicalSpace A]
    [MeasurableSpace A] [OpensMeasurableSpace A] [TopologicalSpace B] [MeasurableSpace B]
    [BorelSpace B] [T2Space B] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) {X : ∀ n, Ω n → A} (hm : ∀ n, Measurable (X n))
    (ht : IsTightMeasureSet (range fun n => (μ n).map (X n))) {f : A → B}
    (hf : Continuous f) : IsTightMeasureSet (range fun n => (μ n).map (f ∘ X n)) := by
  apply (ht.map hf).subset
  rintro _ ⟨n, rfl⟩
  exact ⟨_, mem_range_self n, Measure.map_map hf.measurable (hm n)⟩

/-- Assemble scalar paths into one continuous vector path on the same clock. -/
theorem continuous_pi_fixedPaths {H : ℝ} {ι : Type*} :
    Continuous (ContinuousMap.pi : (ι → C(ClockInterval H, ℝ)) → LimitPaths H ι) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_pi fun i => continuous_eval.comp
    (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)

end NestedSampling
