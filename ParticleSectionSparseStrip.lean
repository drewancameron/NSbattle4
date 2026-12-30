module

public import ParticleSectionSparse

/-! # A common sparse envelope for changing either strict cutoff

The strip pays for changing the mask itself. Below the strip the change
of conditional mean is dominated by the probability of landing in the
strip under the outer section. The envelope covers both orders of cuts.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Growing
open Pool

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    (D : Kernel X W) (Q : Kernel W X) [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {a b u v : ℝ}

def stripEnvelope (z : X → ℝ) (a b : ℝ) (x : X) :=
  min 1 (strip z a b x + maskedStep D Q z b (strip z a b) x)

theorem stripEnvelope_unit (hz : Measurable z) (a b : ℝ) :
    Measurable (stripEnvelope D Q z a b) ∧ 0 ≤ stripEnvelope D Q z a b ∧
      ∀ x, stripEnvelope D Q z a b x ≤ 1 := by
  refine ⟨measurable_const.min ((measurable_strip hz a b).add
    (measurable_maskedStep D Q hz _ (measurable_strip hz a b))),fun x =>
      le_min zero_le_one (add_nonneg ?_ ?_),fun _ => min_le_left _ _⟩
  · unfold strip; split <;> simp
  · unfold maskedStep
    split
    · exact (sectionStep_strip_mem D Q hz a b x).1
    · exact le_rfl

theorem stripEnvelope_dominates (hz : Measurable z) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (x : X) :
    |(maskedStep D Q z u f x - maskedStep D Q z v f x) / 2| ≤ stripEnvelope D Q z a b x ∧
    |((if z x < u then f x else 0) - (if z x < v then f x else 0)) / 2| ≤
      stripEnvelope D Q z a b x := by
  have hn := (stripEnvelope_unit D Q hz a b).2.1 x
  have half {r s : ℝ} (hr : |r| ≤ 1) (hs : |s| ≤ 1) : |(r-s)/2| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_sub r s]
  have ht := half (abs_maskedStep D Q hz u hb x) (abs_maskedStep D Q hz v hb x)
  by_cases hx : z x < a
  · have hu' := hx.trans_le hu.1
    have hv' := hx.trans_le hv.1
    have hb' := hu'.trans_le hu.2
    refine ⟨le_min ht ?_, by simpa [hu',hv'] using (show 0 ≤ stripEnvelope D Q z a b x from hn)⟩
    simp only [maskedStep,ite_eq_left hu',ite_eq_left hv',ite_eq_left hb',strip,
      ite_eq_right (show ¬ (a ≤ z x ∧ z x < b) from fun h => hx.not_ge h.1),zero_add]
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀' (by norm_num : (0:ℝ) < 2)]
    rcases le_total u v with h|h
    · rw [abs_sub_comm]
      exact sectionStep_strip_le D Q hz hf hb hu.1 h hv.2 x
    · exact sectionStep_strip_le D Q hz hf hb hv.1 h hu.2 x
  by_cases hx' : z x < b
  · have he : stripEnvelope D Q z a b x = 1 := by
      unfold stripEnvelope
      apply min_eq_left
      rw [show strip z a b x = 1 from ite_eq_left ⟨not_lt.mp hx,hx'⟩,
        maskedStep,ite_eq_left hx']
      exact le_add_of_nonneg_right (sectionStep_strip_mem D Q hz a b x).1
    rw [he]
    exact ⟨ht,half (by split <;> simp [hb]) (by split <;> simp [hb])⟩
  · have hu' : ¬ z x < u := fun h => hx' (h.trans_le hu.2)
    have hv' : ¬ z x < v := fun h => hx' (h.trans_le hv.2)
    simp [maskedStep,hu',hv',show 0 ≤ stripEnvelope D Q z a b x from hn]

variable {D Q} {π : Measure X} [IsProbabilityMeasure π] {ν : Measure W} [IsProbabilityMeasure ν]

theorem stripEnvelope_integral (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hu : π.map z = unitDraw) (hab : a ≤ b) :
    (∫ x, stripEnvelope D Q z a b x ∂π) ≤ 2 * (b-a) := by
  have hi : Integrable (strip z a b) π := .of_bound
    (measurable_strip hz _ _).aestronglyMeasurable 1 (ae_of_all _ (abs_strip_le _ _ _))
  have hj : Integrable (maskedStep D Q z b (strip z a b)) π := .of_bound
    (measurable_maskedStep D Q hz b (measurable_strip hz a b)).aestronglyMeasurable 1
    (ae_of_all _ (abs_maskedStep D Q hz b (abs_strip_le _ _ _)))
  have hk : (∫ x, maskedStep D Q z b (strip z a b) x ∂π) ≤ b-a := by
    change (∫ x, {x | z x < b}.indicator (sectionStep D Q z b (strip z a b)) x ∂π) ≤ _
    rw [integral_indicator (measurableSet_lt hz measurable_const)]
    exact sectionStep_strip_integral h hz hu hab
  refine le_trans (integral_mono_of_nonneg
    (ae_of_all _ (stripEnvelope_unit D Q hz a b).2.1)
    (show Integrable (fun x => strip z a b x + maskedStep D Q z b (strip z a b) x) π from hi.add hj)
    (ae_of_all _ fun _ => min_le_right _ _)) ?_
  rw [integral_add hi hj,two_mul]
  exact add_le_add (strip_uniform hz hu hab) hk

end ParticleReview.Growing
