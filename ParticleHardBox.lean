module

public import ParticleCurvedRidge
import Mathlib.MeasureTheory.Group.Measure

/-! # Uniform square proposals and translated displacement events

The prior is planar volume restricted to the open unit square. From
a seed in its closure the displacement always lies in the closed
square of radius one. For an arbitrary seed impose this second
restriction explicitly. Translation preserves the planar volume. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Hard
open CurvedRidge

private theorem prior_sub_of_subset (a : ℝ × ℝ) {S A : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (h : ∀ b ∈ A, b ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 →
      b - a ∈ S ∩ Icc ((-1:ℝ),(-1:ℝ)) (1,1)) :
    prior.real A ≤ volume.real (S ∩ Icc ((-1:ℝ),(-1:ℝ)) (1,1)) := by
  rw [measureReal_def,measureReal_def,prior,unitDraw,Measure.prod_restrict,
    ← Measure.volume_eq_prod,Measure.restrict_apply' (measurableSet_Ioo.prod measurableSet_Ioo)]
  refine ENNReal.toReal_mono
    (measure_ne_top_of_subset inter_subset_right isCompact_Icc.measure_ne_top) ?_
  have ht : MeasurableSet (S ∩ Icc ((-1:ℝ),(-1:ℝ)) (1,1)) := hS.inter measurableSet_Icc
  have hp : MeasurePreserving (fun b : ℝ × ℝ => b - a) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_sub_right volume a.1).prod (measurePreserving_sub_right volume a.2)
  rw [← hp.measure_preimage ht.nullMeasurableSet]
  exact measure_mono fun b hb => h b hb.1 hb.2

/-- The displacement restriction makes the bound independent of the seed,
including seeds outside the prior support. -/
theorem prior_sub_box (a : ℝ × ℝ) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    prior.real {b | b - a ∈ S ∧ b - a ∈ Icc ((-1:ℝ),(-1:ℝ)) (1,1)} ≤
      volume.real (S ∩ Icc ((-1:ℝ),(-1:ℝ)) (1,1)) :=
  prior_sub_of_subset a hS fun _ hb _ => hb

/-- Boundary seeds are included. No regularity of S beyond measurability
is needed, even if its intersection with the displacement box is null. -/
theorem prior_sub {a : ℝ × ℝ} (ha : a ∈ Icc ((0:ℝ),0) (1,1))
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    prior.real {b | b - a ∈ S} ≤ volume.real (S ∩ Icc ((-1:ℝ),(-1:ℝ)) (1,1)) := by
  refine prior_sub_of_subset a hS fun b hb h => ⟨hb,?_⟩
  change (-1 ≤ b.1 - a.1 ∧ -1 ≤ b.2 - a.2) ∧ (b.1 - a.1 ≤ 1 ∧ b.2 - a.2 ≤ 1)
  change (0 ≤ a.1 ∧ 0 ≤ a.2) ∧ (a.1 ≤ 1 ∧ a.2 ≤ 1) at ha
  change (0 < b.1 ∧ b.1 < 1) ∧ (0 < b.2 ∧ b.2 < 1) at h
  constructor <;> constructor <;> linarith only [ha.1.1,ha.1.2,ha.2.1,ha.2.2,
    h.1.1,h.1.2,h.2.1,h.2.2]

end ParticleReview.Hard
