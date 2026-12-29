module

public import InitialBirthCLT
import all InitialBirthCLT
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Existence of a weak limit from tightness and scalar characteristic functions

An eventual tail bound suffices because each of the finitely many
remaining laws is tight. A subsequential limit identifies the pointwise
limits of the characteristic functions without choosing a candidate law. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

private theorem mesh_laws_tight (D : SamplerData d) (X : ∀ n, Noise D n → ℝ)
    (hm : ∀ n, Measurable (X n))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ n in atTop,
      (runLaw D n).real {ω | R ≤ |X n ω|} ≤ ε) :
    IsTightMeasureSet (range fun n => (runLaw D n).map (X n)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro η hη
  let e := min η 1
  have he : 0 < e := lt_min hη zero_lt_one
  have he' : e ≠ ⊤ := ne_of_lt ((min_le_right η 1).trans_lt ENNReal.one_lt_top)
  obtain ⟨R,hr⟩ := ht e.toReal (ENNReal.toReal_pos he.ne' he')
  obtain ⟨N,hN⟩ := eventually_atTop.mp hr
  have hsmall (i : Fin N) : ∃ K : Set ℝ, IsCompact K ∧ (runLaw D i).map (X i) Kᶜ ≤ η := by
    have h : IsTightMeasureSet {(runLaw D i).map (X i)} := isTightMeasureSet_singleton
    obtain ⟨K,hK,hp⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h η hη
    exact ⟨K,hK,hp _ (mem_singleton _)⟩
  choose K hK hb using hsmall
  refine ⟨(⋃ i, K i) ∪ Icc (-R) R,(isCompact_iUnion hK).union isCompact_Icc,?_⟩
  rintro _ ⟨n,rfl⟩
  rcases lt_or_ge n N with hn|hn
  · refine le_trans (measure_mono (compl_subset_compl.mpr ?_)) (hb ⟨n,hn⟩)
    exact subset_trans (subset_iUnion K ⟨n,hn⟩) subset_union_left
  apply le_trans (measure_mono (compl_subset_compl.mpr subset_union_right))
  rw [Measure.map_apply (hm n) measurableSet_Icc.compl,← ofReal_measureReal]
  apply le_trans (ENNReal.ofReal_le_ofReal ((measureReal_mono ?_).trans (hN n hn)))
  · rw [ENNReal.ofReal_toReal he']
    exact min_le_left ..
  intro ω hω
  exact le_of_not_gt fun h => hω (abs_le.mp (le_of_lt h))

theorem mesh_weak_of_char (D : SamplerData d) (X : ∀ n, Noise D n → ℝ)
    (hm : ∀ n, Measurable (X n))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ n in atTop,
      (runLaw D n).real {ω | R ≤ |X n ω|} ≤ ε)
    (hc : ∀ t : ℝ, ∃ c : ℂ, Tendsto (fun n =>
      ∫ ω, Complex.exp ((t * X n ω : ℝ) * Complex.I) ∂runLaw D n) atTop (𝓝 c)) :
    ∃ μ : ProbabilityMeasure ℝ, Tendsto (β := ProbabilityMeasure ℝ) (fun n =>
      (⟨(runLaw D n).map (X n), (Measure.isProbabilityMeasure_map_iff (hm n).aemeasurable).mpr inferInstance⟩ :
        ProbabilityMeasure ℝ)) atTop (𝓝 μ) := by
  let P : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨(runLaw D n).map (X n),(Measure.isProbabilityMeasure_map_iff (hm n).aemeasurable).mpr inferInstance⟩
  have hcl : IsCompact (closure (range P)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply (mesh_laws_tight D X hm ht).subset
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact mem_range_self n
  obtain ⟨μ,_,s,hs,hlim⟩ := hcl.tendsto_subseq (x := P) (fun n => subset_closure (mem_range_self n))
  refine ⟨μ,ProbabilityMeasure.tendsto_of_tendsto_charFun ?_⟩
  intro t
  obtain ⟨c,hc'⟩ := hc t
  have h : Tendsto (fun n => charFun (P n) t) atTop (𝓝 c) :=
    hc'.congr fun n => (charFun_row (hm n).aemeasurable t).symm
  have he : c = charFun μ t := tendsto_nhds_unique (h.comp hs.tendsto_atTop)
    (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hlim t)
  rw [← he]
  exact h

end ParticleReview.Shrinking
