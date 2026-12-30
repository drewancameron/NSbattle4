module

public import ParticlePoolFibres
public import ParticleMenuProduct

/-! # Finite retained coordinates, with or without a carried tie rank

Positive mass of each retained coordinate gives absolute continuity
of its redraw law with respect to the full prior. A uniform marginal
rank therefore excludes atoms in every section. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter
namespace ParticleReview.Pool

variable {X : Type} [MeasurableSpace X] {r : ℕ}

theorem continuous_mass_of_ac {π ρ : Measure X} [IsProbabilityMeasure ρ]
    (h : ρ ≪ π) {z : X → ℝ} (hz : Measurable z) (hu : π.map z = unitDraw) :
    Continuous (mass ρ z) := by
  have hc := h.map hz
  rw [hu] at hc
  let : NullSingletonClass unitDraw := by unfold unitDraw; infer_instance
  refine continuous_iff_continuousAt.mpr fun a => ?_
  unfold mass
  apply continuousAt_of_dominated (bound := fun _ => (1 : ℝ))
  · exact Eventually.of_forall fun b => (Measurable.ite
      (measurableSet_lt hz measurable_const) measurable_const measurable_const).aestronglyMeasurable
  · exact Eventually.of_forall fun b => ae_of_all _ fun x => by split <;> simp
  · exact integrable_const _
  · have hn : ∀ᵐ x ∂ρ, z x ≠ a := by
      rw [ae_iff]
      simp only [not_not]
      change ρ (z ⁻¹' {a}) = 0
      rw [← Measure.map_apply hz (measurableSet_singleton _)]
      exact hc (measure_singleton _)
    filter_upwards [hn] with x hx
    rcases lt_or_gt_of_ne hx with h|h
    · apply (continuousAt_const (y := (1 : ℝ))).congr_of_eventuallyEq
      filter_upwards [continuousAt_id.eventually_const_lt h] with s hs
      simp [show z x < s from hs]
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [continuousAt_id.eventually_lt_const h] with s hs
      simp [(show s < z x from hs).not_gt]

def fibresOfSections {π : Measure X} {R : Kernel X X} {z : X → ℝ}
    (hz : Measurable z) (hu : π.map z = unitDraw) {index : X → Fin r} (hi : Measurable index)
    (ρ : Fin r → Measure X) [∀ i, IsProbabilityMeasure (ρ i)]
    (hac : ∀ i, ρ i ≪ π) (hm : ∀ i, (ρ i).map index = Measure.dirac i)
    (hr : ∀ x, R x = ρ (index x)) : Fibres R z r where
  index := index
  measurable := hi
  stable x := by
    rw [hr x]
    have ha : ∀ᵐ y ∂ρ (index x), index y = index x := by
      have hdir : ∀ᵐ i ∂(ρ (index x)).map index, i = index x := by
        rw [hm, ae_dirac_eq]
        simp
      exact ae_of_ae_map hi.aemeasurable hdir
    filter_upwards [ha] with y hy
    rw [hr y, hy]
  same x y h := by
    rw [hr x, hr y] at h
    apply dirac_eq_dirac_iff.mp
    rw [← hm, ← hm, h]
  q a i := mass (ρ i) z a
  continuous := continuous_pi fun i => continuous_mass_of_ac (hac i) hz hu
  law a x := by rw [hr x]

variable (ν : Measure (Fin r)) (μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hν : ∀ i, ν {i} ≠ 0)

omit [IsProbabilityMeasure ν] in
include hν in
theorem dirac_ac (i : Fin r) : Measure.dirac i ≪ ν := by
  intro s hs
  have hn : i ∉ s := fun h => hν i (measure_mono_null (Set.singleton_subset_iff.mpr h) hs)
  simp [hn]

theorem redraw_product (x : Fin r × X) :
    Menu.redrawSnd μ x = (Measure.dirac x.1).prod μ := by
  rw [Menu.redrawSnd, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply]

def productFibres (hν : ∀ i, ν {i} ≠ 0) {z : Fin r × X → ℝ} (hz : Measurable z)
    (hu : (ν.prod μ).map z = unitDraw) : Fibres (Menu.redrawSnd μ) z r :=
  fibresOfSections hz hu measurable_fst (fun i => (Measure.dirac i).prod μ)
    (fun i => (dirac_ac ν hν i).prod Measure.AbsolutelyContinuous.rfl)
    (fun _ => Measure.fst_prod) (redraw_product μ)

def carriedFibres (hν : ∀ i, ν {i} ≠ 0) {z : (Fin r × X) × ℝ → ℝ} (hz : Measurable z)
    (hu : ((ν.prod μ).prod unitDraw).map z = unitDraw) :
    Fibres (RandomRank.augment (Menu.redrawSnd μ)) z r :=
  fibresOfSections hz hu measurable_fst.fst (fun i => ((Measure.dirac i).prod μ).prod unitDraw)
    (fun i => ((dirac_ac ν hν i).prod Measure.AbsolutelyContinuous.rfl).prod
      Measure.AbsolutelyContinuous.rfl)
    (fun i => by
      change Measure.map (Prod.fst ∘ Prod.fst) _ = _
      rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul])
    (fun x => by rw [RandomRank.augment_apply, redraw_product μ])

end ParticleReview.Pool
