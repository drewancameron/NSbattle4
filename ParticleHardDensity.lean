module

public import ParticleHardPrior
import Mathlib.MeasureTheory.Group.Measure

/-! # Hard proposals with a bounded density on the whole plane

Only the displacement is confined to a box. The physical prior need
not have bounded support or moments. A moving proposal dominated by
planar volume away from the seed may have arbitrary diagonal mass. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
open scoped ENNReal
namespace ParticleReview.Hard

/-- The translated closed shell has finite area even for indefinite
shapes on the ambient parameter cube. -/
theorem volume_change (p q : Gate.Shape) (a : ℝ × ℝ) :
    volume (changeSet p q a) ≤ ENNReal.ofReal (64 * dist p q) := by
  let S := {x | x ∈ box ∧ |level p x - 1| ≤ 8 * dist p q}
  have hm : MeasurableSet S := measurableSet_Icc.inter (measurableSet_le
    (continuous_abs.comp ((continuous_level p).sub continuous_const)).measurable measurable_const)
  have hf : volume S ≠ ⊤ := measure_ne_top_of_subset (fun _ hx => hx.1) box_finite
  have ht : MeasurePreserving (fun b : ℝ × ℝ => b - a) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_sub_right volume a.1).prod (measurePreserving_sub_right volume a.2)
  have hs : changeSet p q a ⊆ (fun b => b - a) ⁻¹' S := by
    intro b hb
    exact (mismatch p q (b - a) hb).symm
  refine (measure_mono hs).trans ?_
  rw [ht.measure_preimage hm.nullMeasurableSet]
  have hv : volume.real S ≤ 64 * dist p q :=
    (annulus_volume_eight (continuous_level p) (level_smul p)
      (show 0 ≤ 8 * dist p q by positivity)).trans_eq (by ring)
  exact (ENNReal.ofReal_toReal hf).symm.le.trans (ENNReal.ofReal_le_ofReal hv)

/-- Uniform density domination only on sets avoiding the seed. -/
theorem volume_averaged {R : (ℝ × ℝ) → Measure (ℝ × ℝ)} [∀ a, IsFiniteMeasure (R a)]
    {C : ℝ} (hc : 0 ≤ C)
    (hd : ∀ a V, MeasurableSet V → a ∉ V → R a V ≤ ENNReal.ofReal C * volume V) :
    Averaged ellipsoid R (C * 64) := by
  intro p q a
  rw [variation_eq,mul_assoc,measureReal_def]
  have ha : a ∉ changeSet p q a := by simp [changeSet,pass,box,level,Gate.form]
  have hv := (hd a _ (measurable_changeSet p q a) ha).trans
    (mul_le_mul_right (volume_change p q a) _)
  rw [← ENNReal.ofReal_mul hc] at hv
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans_eq (ENNReal.toReal_ofReal (by positivity))

/-- Clipping is used only in the fit. The gate still uses physical displacements. -/
def clip (b x : ℝ) : ℝ := max (-b) (min b x)

theorem clip_feature {f : ℝ × ℝ → ℝ} (hf : Measurable f) {b : ℝ} (hb : 0 < b)
    (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] :
    Measurable (clip b ∘ f) ∧ MemLp (clip b ∘ f) 2 π := by
  have h : Measurable (clip b ∘ f) := measurable_const.max (measurable_const.min hf)
  refine ⟨h,.of_bound h.aestronglyMeasurable b (ae_of_all _ fun x => ?_)⟩
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

end ParticleReview.Hard
