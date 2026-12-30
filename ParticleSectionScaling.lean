module

public import ParticleSectionLimit

/-! # Scaling a direct section report and its limiting Gaussian law

The direct history and the chosen event index stay fixed when the
reported mark is scaled. The variance scales by the square of the
multiplier, including at zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Growing
open Pool Location

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ∀ n, DirectNoise X Ω n → ℝ} {V : ℝ}

theorem SectionGaussian.const_mul (h : SectionGaussian π μ Y V) (c : ℝ) :
    SectionGaussian π μ (fun n ζ => c * Y n ζ) (c^2 * V) := by
  unfold SectionGaussian at h ⊢
  have hc := h.continuous_comp (g := fun x : ℝ => c * x) (by fun_prop)
  have he : (gaussianReal 0 V.toNNReal).map (c * ·) =
      gaussianReal 0 (c^2 * V).toNNReal := by
    rw [gaussianReal_map_const_mul,mul_zero,Real.toNNReal_mul (sq_nonneg _)]
    congr 2
    exact Subtype.ext (Real.coe_toNNReal _ (sq_nonneg _)).symm
  refine ⟨hc.forall_aemeasurable,aemeasurable_id,?_⟩
  simpa only [Function.comp_def,id_eq,Measure.map_id,he] using hc.tendsto

omit [MeasurableSpace Ω] in
theorem sectionReport_const_mul (π : Measure X) (z : X → ℝ) (F : ℝ → X → Ω → X)
    (f : X → ℝ) (c : ℝ) {n : ℕ} (j : ℕ) (ζ : DirectNoise X Ω n) :
    sectionReport π z F (fun x => c * f x) j ζ = c * sectionReport π z F f j ζ := by
  have hd (ξ : History X n) :
      History.deadSum z (fun x => c * f x) n j ξ = c * History.deadSum z f n j ξ := by
    unfold History.deadSum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [sectionReport,sectionReport,History.total,History.total,hd,integral_const_mul]
  unfold History.liveMean
  rw [← Finset.mul_sum]
  ring

theorem SectionGaussian.of_div {z f : X → ℝ} {F : ℝ → X → Ω → X}
    {J : ∀ n, DirectNoise X Ω n → ℕ} {c : ℝ}
    (h : SectionGaussian π μ (fun n ζ => sectionReport π z F (fun x => f x / c) (J n ζ) ζ) V)
    (hc : 0 < c) :
    SectionGaussian π μ (fun n ζ => sectionReport π z F f (J n ζ) ζ) (c^2 * V) := by
  have he : (fun x => c * (f x / c)) = f := funext fun x => mul_div_cancel₀ _ hc.ne'
  simpa only [← sectionReport_const_mul, he] using h.const_mul c

end ParticleReview.Growing
