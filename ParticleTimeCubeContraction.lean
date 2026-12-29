module

public import Mathlib.MeasureTheory.Integral.Prod

/-! # Strict tail comparison after an affine map and independent noise

For a positive scale, every section of the strict tail event is again a
strict tail event. Integrating these sections against the same independent
noise law preserves the error bound, including at atoms.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace ParticleReview.Shrinking.TimeClosure
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {X : Ω → ℝ} {Y : Ω' → ℝ} (G : Measure ℝ) [IsProbabilityMeasure G] {a : ℝ}

/-- At a fixed noise draw z, undoing the positive affine map changes
the strict threshold to (y - w z)/a + b. -/
theorem affine_tail_integral (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : Measurable X) (ha : 0 < a) (b w y : ℝ) :
    let T := fun z : ℝ => P.real {x | (y - w*z)/a + b < X x}
    Integrable T G ∧
      ((P.prod G).map (fun q => a * (X q.1 - b) + w * q.2)).real (Ioi y) =
        ∫ z, T z ∂G := by
  intro T
  let F (q : Ω × ℝ) := a * (X q.1 - b) + w * q.2
  have hm : Measurable F :=
    (((hX.comp measurable_fst).sub_const b).const_mul a).add (measurable_snd.const_mul w)
  let A := F ⁻¹' Ioi y
  have hA : MeasurableSet A := measurableSet_Ioi.preimage hm
  have hi : Integrable (A.indicator (1 : Ω × ℝ → ℝ)) (P.prod G) :=
    (integrable_const (1:ℝ)).indicator hA
  have hs (z : ℝ) : (∫ x, A.indicator (1 : Ω × ℝ → ℝ) (x,z) ∂P) = T z := by
    let S := (fun x : Ω => (x,z)) ⁻¹' A
    have hS : MeasurableSet S := hA.preimage measurable_prodMk_right
    have he : S = {x | (y - w*z)/a + b < X x} := by
      ext x
      change y < a * (X x - b) + w*z ↔ (y - w*z)/a + b < X x
      rw [← lt_sub_iff_add_lt,div_lt_iff₀' ha,sub_lt_iff_lt_add]
    calc
      _ = ∫ x, S.indicator (1 : Ω → ℝ) x ∂P :=
        integral_congr_ae (ae_of_all _ fun _ => (Set.indicator_comp_right
          (s := A) (g := (1 : Ω × ℝ → ℝ)) (fun x : Ω => (x,z))).symm)
      _ = P.real S := integral_indicator_one hS
      _ = T z := congrArg P.real he
  refine ⟨by simpa only [hs] using hi.integral_prod_right,?_⟩
  have hmap : ((P.prod G).map F).real (Ioi y) = (P.prod G).real A :=
    congrArg ENNReal.toReal (Measure.map_apply hm measurableSet_Ioi)
  rw [hmap,← integral_indicator_one hA,integral_prod_symm _ hi]
  simp_rw [hs]

/-- A common independent noise law and a positive affine transformation
do not increase a uniform strict tail error. The noise coefficient w is
arbitrary, and in particular may be zero. -/
theorem affine_tail_contraction (hX : Measurable X) (hY : Measurable Y) {ε : ℝ}
    (h : ∀ t : ℝ, |P.real {x | t < X x} - Q.real {x | t < Y x}| ≤ ε)
    (ha : 0 < a) (b w y : ℝ) :
    |((P.prod G).map (fun q => a * (X q.1 - b) + w * q.2)).real (Ioi y) -
     ((Q.prod G).map (fun q => a * (Y q.1 - b) + w * q.2)).real (Ioi y)| ≤ ε := by
  obtain ⟨hi,he⟩ := affine_tail_integral G P hX ha b w y
  obtain ⟨hj,hf⟩ := affine_tail_integral G Q hY ha b w y
  rw [he,hf,← integral_sub hi hj,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ε) (ae_of_all _ fun z => ?_)).trans_eq
    (by rw [probReal_univ,mul_one])
  rw [Real.norm_eq_abs]
  exact h ((y - w*z)/a + b)

end ParticleReview.Shrinking.TimeClosure
