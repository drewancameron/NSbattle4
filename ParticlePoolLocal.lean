module

public import ParticlePoolExact

/-! # A common envelope on cuts with a positive lower section mass

At a fixed seed it suffices to bound positive masses for almost every
auxiliary draw from that seed. The bound is independent of the cut and
the pool size as long as the same lower bound applies.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace ParticleReview.Pool

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    {z f : X → ℝ} {a B c : ℝ}

private theorem local_section (μ : Measure X) [IsProbabilityMeasure μ]
    (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (h0 : 0 ≤ f) (hc : 0 < c) (x : X)
    (hq : mass μ z a = 0 ∨ c ≤ mass μ z a) :
    sectionMean μ z a f x ≤ f x + (∫ y, f y ∂μ) / c ∧
    ∀ m, op μ m z a f x ≤ f x + (∫ y, f y ∂μ) / c := by
  let L := f x + (∫ y, f y ∂μ) / c
  have hx : f x ≤ L := le_add_of_nonneg_right (div_nonneg (integral_nonneg h0) hc.le)
  have hs : sectionMean μ z a f x ≤ L := by
    unfold sectionMean
    split
    · exact hx
    next h =>
      have hp := hq.resolve_left h
      have hi : Integrable f μ := .of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
      have hn : (∫ y, if z y < a then f y else 0 ∂μ) ≤ ∫ y, f y ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y => ?_) hi (ae_of_all _ fun y => ?_)
        · simp only [Pi.zero_apply]
          split <;> [exact h0 y; exact le_rfl]
        · change (if z y < a then f y else 0) ≤ f y
          split <;> [exact le_rfl; exact h0 y]
      exact (div_le_div_of_nonneg_right hn (hc.le.trans hp)).trans
        ((div_le_div_of_nonneg_left (integral_nonneg h0) hc hp).trans
          (le_add_of_nonneg_left (h0 x)))
  refine ⟨hs, fun m => ?_⟩
  have hq' : mass μ z a ∈ Icc (0:ℝ) 1 := by
    have h : mass μ z a = μ.real {y | z y < a} :=
      integral_indicator_one (measurableSet_lt hz measurable_const)
    rw [h]
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hh := hold_bounds m hq'
  have hl := (pow_nonneg (sub_nonneg.mpr hq'.2) m).trans hh.1
  change op μ m z a f x ≤ L
  linarith [op_bias μ m hz hf hb a x, mul_le_mul_of_nonneg_left hx hl,
    mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hh.2)]

variable (D : Kernel X W) (Q : Kernel W X) [IsMarkovKernel D] [IsMarkovKernel Q]

/-- One envelope controls exact redraw and every finite pool. A null
section simply retains the seed, including on the boundary. -/
theorem local_bounds (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (h0 : 0 ≤ f) (hc : 0 < c) (x : X)
    (hq : ∀ᵐ w ∂D x, mass (Q w) z a = 0 ∨ c ≤ mass (Q w) z a) :
    sectionStep D Q z a f x ≤ f x + redraw D Q f x / c ∧
    ∀ m, step D Q m z a f x ≤ f x + redraw D Q f x / c := by
  have hi : Integrable (fun w => ∫ y, f y ∂Q w) (D x) :=
    .of_bound hf.stronglyMeasurable.integral_kernel.aestronglyMeasurable B
      (ae_of_all _ fun w => abs_expect_le (Q w) hb)
  have hu : Integrable (fun w => f x + (∫ y, f y ∂Q w) / c) (D x) :=
    (integrable_const _).add (hi.div_const _)
  have he : (∫ w, f x + (∫ y, f y ∂Q w) / c ∂D x) = f x + redraw D Q f x / c := by
    rw [integral_add (integrable_const _) (hi.div_const _), integral_const, probReal_univ,
      one_smul, integral_div]
    rfl
  have hj : Integrable (fun w => sectionMean (Q w) z a f x) (D x) :=
    .of_bound ((measurable_sectionMean Q hz hf a).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
        (ae_of_all _ fun w => abs_sectionMean_le _ hz hb a x)
  rw [← he]
  exact ⟨integral_mono_ae hj hu (hq.mono fun w hw =>
    (local_section (Q w) hz hf hb h0 hc x hw).1),
    fun m => integral_mono_ae (integrable_conditional D Q m hz hf hb a x) hu
      (hq.mono fun w hw => (local_section (Q w) hz hf hb h0 hc x hw).2 m)⟩

variable {π : Measure X} {ν : Measure W} [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]

/-- Exact prior cost of the common envelope under the joint-law identity. -/
theorem local_cost (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (c : ℝ) :
    (∫ x, f x + redraw D Q f x / c ∂π) = (1 + 1/c) * ∫ x, f x ∂π := by
  have hi : Integrable f π := .of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  have hj : Integrable (redraw D Q f) π :=
    .of_bound (measurable_redraw D Q hf).aestronglyMeasurable B
      (ae_of_all _ (abs_redraw_le D Q hb))
  rw [integral_add hi (hj.div_const _), integral_div, redraw_invariant h hf hb]
  ring

end ParticleReview.Pool
