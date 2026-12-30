module

public import ParticleHardEvent

/-! # An exceptional set that can depend on the realised victim

Fix the first label and the prospective parent before integrating over
the other survivor. This permits the comparison sets, and the exceptional
section of the remaining coordinate, to depend on the victim's rank. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Location
open CurvedRidge

private abbrev Pnt := ℝ × ℝ

private theorem unpack_law :
    MeasurePreserving (fun X : Label 1 → Pnt => (X 0,X 1,X 2))
      (Measure.pi (fun _ : Label 1 => prior)) (prior.prod (prior.prod prior)) := by
  have h := ((MeasurePreserving.id prior).prod (measurePreserving_finTwoArrow prior)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (2+1) => prior) 0)
  convert h using 1
  funext X
  change (X 0,X 1,X 2) = (X 0,X ((0 : Fin 3).succAbove 0),X ((0 : Fin 3).succAbove 1))
  rw [Fin.succAbove_zero]
  rfl

theorem measurable_cloud {U : Set (ℝ × ℝ)} (hU : MeasurableSet U)
    {Q : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → Prop}
    (hm : MeasurableSet {t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ × ℝ | Q t.1 t.2.1 t.2.2}) :
    MeasurableSet {X : Label 1 → ℝ × ℝ |
      X 0 ∈ U ∧ X 1 ∈ Hard.core ∧ X 2 ∈ Hard.core ∧ Q (X 0) (X 1) (X 2)} := by
  have hc : MeasurableSet Hard.core := measurableSet_Ioo.prod measurableSet_Ioo
  have hrel : MeasurableSet {X : Label 1 → ℝ × ℝ | Q (X 0) (X 1) (X 2)} :=
    unpack_law.measurable hm
  exact (measurable_pi_apply 0 hU).inter ((measurable_pi_apply 1 hc).inter
    ((measurable_pi_apply 2 hc).inter hrel))

theorem cloud_mass {U : Set (ℝ × ℝ)} (hU : MeasurableSet U)
    {Q : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → Prop}
    (hm : MeasurableSet {t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ × ℝ | Q t.1 t.2.1 t.2.2})
    (hq : ∀ u ∈ U, ∀ x ∈ Hard.core, ∀ᵐ y ∂prior, Q u x y) :
    prior U * (prior Hard.core * prior Hard.core) ≤
      (Measure.pi (fun _ : Label 1 => prior))
        {X | X 0 ∈ U ∧ X 1 ∈ Hard.core ∧ X 2 ∈ Hard.core ∧ Q (X 0) (X 1) (X 2)} := by
  have hc : MeasurableSet Hard.core := measurableSet_Ioo.prod measurableSet_Ioo
  let T := {t : Pnt × Pnt × Pnt | t.1 ∈ U → t.2.1 ∈ Hard.core → Q t.1 t.2.1 t.2.2}
  have ht : MeasurableSet T := by
    have he : T = (Prod.fst ⁻¹' U)ᶜ ∪
        (((fun t : Pnt × Pnt × Pnt => t.2.1) ⁻¹' Hard.core)ᶜ ∪
          {t | Q t.1 t.2.1 t.2.2}) := by
      ext t
      simp only [T,mem_ofPred_eq,mem_union,mem_compl_iff,mem_preimage,imp_iff_not_or]
    rw [he]
    exact (measurable_fst hU).compl.union ((measurable_snd.fst hc).compl.union hm)
  have h : ∀ᵐ t ∂prior.prod (prior.prod prior), t ∈ T := by
    refine (Measure.ae_prod_iff_ae_ae ht).mpr (ae_of_all _ fun u => ?_)
    refine (Measure.ae_prod_iff_ae_ae (measurable_prodMk_left ht)).mpr (ae_of_all _ fun x => ?_)
    by_cases hu : u ∈ U
    · by_cases hx : x ∈ Hard.core
      · exact (hq u hu x hx).mono fun y hy _ _ => hy
      exact ae_of_all _ fun _ _ hx' => (hx hx').elim
    exact ae_of_all _ fun _ hu' => (hu hu').elim
  have hbase := Hard.cloud_mass (P := fun X => (X 0,X 1,X 2) ∈ T)
    (Q := fun _ _ => True) (unpack_law.quasiMeasurePreserving.ae h)
    (fun _ _ => ae_of_all _ fun _ => trivial) hU
  refine hbase.trans (measure_mono ?_)
  rintro X ⟨hX,hu,hx,hy,_⟩
  exact ⟨hu,hx,hy,hX hu hx⟩

end ParticleReview.Location
