module

public import ParticleTimeClosureDefs
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Identification of the small-mass limit of the time fit

For each limiting ratio the small-mass limit is a linear image of the joint law of a power
of an exponential variable and the independent evidence Gaussian. The same
image is obtained from the unit power law and a standard Gaussian with the
peak coefficient and the Gaussian standard deviation as multipliers. The
image has no atoms as soon as one of the two multipliers is positive.
-/

@[expose] public section
noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ}

/-- The coefficient of a power law is a scale applied to the unit power law. -/
theorem finePowerLaw_scale {c : ℝ} (hc : 0 < c) (C p : ℝ) :
    finePowerLaw hc C p = (finePowerLaw hc 1 p).map (C * ·) := by
  unfold finePowerLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp

/-- A positive power of an exponential variable with a positive coefficient
has no atoms. -/
theorem finePowerLaw_singleton {c C p : ℝ} (hc : 0 < c) (hC : 0 < C) (hp : 0 < p) (a : ℝ) :
    finePowerLaw hc C p {a} = 0 := by
  unfold finePowerLaw
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton a)]
  refine measure_mono_null (t := Iic 0 ∪ {(a / C) ^ (1 / p)}) ?_
    (measure_union_null (fineExponential_Iic_zero hc) (fineExponential_singleton hc _))
  intro z hz
  by_cases h0 : z ≤ 0
  · exact Or.inl h0
  · right
    have hz0 : 0 < z := lt_of_not_ge h0
    have hz' : C * z ^ p = a := hz
    rw [mem_singleton_iff, ← hz', mul_div_cancel_left₀ _ hC.ne', one_div,
      Real.rpow_rpow_inv hz0.le hp.ne']

theorem finePowerLaw_atomless {c C p : ℝ} (hc : 0 < c) (hC : 0 < C) (hp : 0 < p) :
    NullSingletonClass (finePowerLaw hc C p) :=
  ⟨finePowerLaw_singleton hc hC hp⟩

/-- The evidence Gaussian is a scaled standard Gaussian. -/
theorem fine_gaussian_scale (M : Model d) :
    (gaussianReal 0 1).map (Real.sqrt (lateVariance M) * ·) =
      gaussianReal 0 (lateVariance M).toNNReal := by
  have hV := (lateVariance_pos M).le
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact Subtype.ext ((Real.sq_sqrt hV).trans (Real.coe_toNNReal _ hV).symm)

/-- The limit below the mesh as an image of the unit power law and a standard
Gaussian, and its atomlessness when either multiplier is positive. -/
theorem fine_match (M : Model d) (x : Point d) (j k : ℝ) (hk : 0 < j ∨ 0 < k) :
    let P := fineJointLaw M x (meshPeakCoefficient M x) (peakExponent M)
    let Q := (finePowerLaw (fineRate_pos M x) 1 (peakExponent M)).prod (gaussianReal 0 1)
    let f := fun z : ℝ × ℝ => j * z.1 + k * z.2 / M.evidence
    let g := fun z : ℝ × ℝ => j * meshPeakCoefficient M x * z.1 + 0 +
      k * Real.sqrt (lateVariance M / M.evidence ^ 2) * z.2
    P.map f = Q.map g ∧ NullSingletonClass (P.map f) := by
  intro P Q f g
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hV := lateVariance_pos M
  have hC := meshPeakCoefficient_pos M x
  have hp := peakExponent_pos M
  have hf : Measurable f := by
    change Measurable (fun z : ℝ × ℝ => j * z.1 + k * z.2 / M.evidence)
    fun_prop
  refine ⟨?_, ⟨fun a => ?_⟩⟩
  · have hs : Measurable (Prod.map (meshPeakCoefficient M x * · : ℝ → ℝ)
        (Real.sqrt (lateVariance M) * · : ℝ → ℝ)) := by fun_prop
    have hP : P = Q.map (Prod.map (meshPeakCoefficient M x * ·)
        (Real.sqrt (lateVariance M) * ·)) := by
      change (finePowerLaw (fineRate_pos M x) (meshPeakCoefficient M x) (peakExponent M)).prod
          (gaussianReal 0 (lateVariance M).toNNReal) =
        ((finePowerLaw (fineRate_pos M x) 1 (peakExponent M)).prod (gaussianReal 0 1)).map _
      rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), ← finePowerLaw_scale,
        fine_gaussian_scale]
    rw [hP, Measure.map_map hf hs]
    congr 1
    funext w
    simp only [f, g, Function.comp_apply, Prod.map_fst, Prod.map_snd]
    rw [Real.sqrt_div hV.le, Real.sqrt_sq hz.le]
    field_simp
    ring
  · rw [Measure.map_apply hf (measurableSet_singleton a)]
    have hm : MeasurableSet (f ⁻¹' {a}) := hf (measurableSet_singleton a)
    change ((finePowerLaw (fineRate_pos M x) (meshPeakCoefficient M x) (peakExponent M)).prod
      (gaussianReal 0 (lateVariance M).toNNReal)) (f ⁻¹' {a}) = 0
    by_cases hk0 : k = 0
    · have hj : 0 < j := hk.resolve_right (by rw [hk0]; exact lt_irrefl 0)
      refine measure_mono_null (t := ({a / j} : Set ℝ) ×ˢ (univ : Set ℝ)) ?_ ?_
      · intro w hw
        have hw' : j * w.1 + k * w.2 / M.evidence = a := hw
        rw [hk0, zero_mul, zero_div, add_zero] at hw'
        refine ⟨?_, mem_univ _⟩
        rw [mem_singleton_iff, ← hw', mul_div_cancel_left₀ _ hj.ne']
      · rw [Measure.prod_prod, finePowerLaw_singleton _ hC hp, zero_mul]
    · rw [Measure.prod_apply hm]
      have : NullSingletonClass (gaussianReal 0 (lateVariance M).toNNReal) :=
        nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr hV).ne'
      have h0 : ∀ y : ℝ, gaussianReal 0 (lateVariance M).toNNReal
          (Prod.mk y ⁻¹' (f ⁻¹' {a})) = 0 := by
        intro y
        refine measure_mono_null (t := {(a - j * y) * M.evidence / k}) ?_ (measure_singleton _)
        intro w hw
        have hw' : j * y + k * w / M.evidence = a := hw
        rw [mem_singleton_iff, ← hw']
        field_simp
        ring
      simp only [h0, lintegral_zero]

end ParticleReview.Shrinking.TimeClosure
