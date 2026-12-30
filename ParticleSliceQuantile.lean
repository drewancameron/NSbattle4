module

public import ParticleSliceSampler
public import ParticlePoolProduct
public import ParticleRandomRankAtomless

/-! # Uniformising an atomless section rank

The strict distribution function may have flat intervals. For every
fixed threshold the transformed strict cut agrees almost surely with
the original one. The exact redraw laws then agree for every seed,
also at cut mass zero. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling Filter
namespace ParticleReview.Slice

variable {X : Type} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]

def cdf (z : X → ℝ) (a : ℝ) := π.real {x | z x < a}

theorem cdf_mono (z : X → ℝ) : Monotone (cdf π z) :=
  fun _ _ hab => measureReal_mono fun _ h => lt_of_lt_of_le h hab

theorem cdf_le_one (z : X → ℝ) (a : ℝ) : cdf π z a ≤ 1 := measureReal_le_one

variable {z : X → ℝ} (hz : Measurable z) [NullSingletonClass (π.map z)]
include hz

theorem cdf_uniform : π.map (cdf π z ∘ z) = unitDraw := by
  have hn : NullSingletonClass (π.map (fun x => -z x)) := by
    constructor
    intro a
    have he : (fun x => -z x) ⁻¹' {a} = z ⁻¹' {-a} := by
      ext x
      simp [neg_eq_iff_eq_neg]
    rw [Measure.map_apply (show Measurable (fun x => -z x) from hz.neg) (measurableSet_singleton a),he,
      ← Measure.map_apply hz (measurableSet_singleton _),measure_singleton]
  have he : cdf π z ∘ z = RandomRank.scoreRank π (fun x => -z x) := by
    funext x
    simp [cdf, RandomRank.scoreRank, RandomRank.above]
  rw [he]
  exact (RandomRank.scoreRank_preserving π hz.neg).map_eq

theorem continuous_cdf : Continuous (cdf π z) := by
  have he : cdf π z = Pool.mass π z := by
    funext a
    exact (integral_indicator_one (measurableSet_lt hz measurable_const)).symm
  rw [he]
  refine continuous_iff_continuousAt.mpr fun a => ?_
  unfold Pool.mass
  apply continuousAt_of_dominated (bound := fun _ => (1 : ℝ))
  · exact Eventually.of_forall fun b => (Measurable.ite
      (measurableSet_lt hz measurable_const) measurable_const measurable_const).aestronglyMeasurable
  · exact Eventually.of_forall fun b => ae_of_all _ fun x => by split <;> simp
  · exact integrable_const _
  · have hn : ∀ᵐ x ∂π, z x ≠ a := ae_of_ae_map hz.aemeasurable
      (show ∀ᵐ y ∂π.map z, y ≠ a from measure_eq_zero_iff_ae_notMem.mp (measure_singleton _))
    filter_upwards [hn] with x hx
    rcases lt_or_gt_of_ne hx with h|h
    · apply (continuousAt_const (y := (1 : ℝ))).congr_of_eventuallyEq
      filter_upwards [continuousAt_id.eventually_const_lt h] with s hs
      simp [show z x < s from hs]
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [continuousAt_id.eventually_lt_const h] with s hs
      simp [(show s < z x from hs).not_gt]

theorem cdf_cut (a : ℝ) :
    ∀ᵐ y ∂π, z y < a ↔ cdf π z (z y) < cdf π z a := by
  let : NullSingletonClass unitDraw := by unfold unitDraw; infer_instance
  have hp : MeasurePreserving (cdf π z ∘ z) π unitDraw :=
    ⟨(cdf_mono π z).measurable.comp hz, cdf_uniform π hz⟩
  have hn : ∀ᵐ r ∂unitDraw, r ≠ cdf π z a :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  filter_upwards [hp.quasiMeasurePreserving.ae hn] with y hy
  exact ⟨fun h => ((cdf_mono π z) h.le).lt_of_ne hy,
    fun h => lt_of_not_ge fun h' => h.not_ge (cdf_mono π z h')⟩

theorem exact_cdf (a : ℝ) (x : X) :
    Slice.exact π (cdf π z ∘ z) (cdf π z a) x = Slice.exact π z a x := by
  have he : {y | (cdf π z ∘ z) y < cdf π z a} =ᵐ[π] {y | z y < a} := by
    filter_upwards [cdf_cut π hz a] with y hy
    exact propext hy.symm
  rw [Slice.exact,Slice.exact,measure_congr he,ProbabilityTheory.cond,ProbabilityTheory.cond,
    measure_congr he,Measure.restrict_congr_set he]

end ParticleReview.Slice
