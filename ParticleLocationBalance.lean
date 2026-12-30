module

public import ParticleLocationKernel

/-! # Balance and bounded tests for a symmetric jump density

The moving flux on two Borel sets swaps by symmetry and Tonelli's theorem.
The holding probability contributes only on their intersection. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Location.Family
variable {E : Type*} [MeasurableSpace E] {π : Measure E} [IsProbabilityMeasure π]
  (F : Family E π) (p : Gate.Shape)

omit [IsProbabilityMeasure π] in
theorem measurable_density :
    Measurable (Function.uncurry fun a b => ENNReal.ofReal (F.w p a b)) := by
  have h : Measurable fun z : E × E => (p,z) := measurable_const.prodMk measurable_id
  exact (F.measurable.comp h).ennreal_ofReal

theorem flux {A B : Set E} (hB : MeasurableSet B) :
    (∫⁻ a in A, F.kernel p a B ∂π) =
      (∫⁻ a in A, ∫⁻ b in B, ENNReal.ofReal (F.w p a b) ∂π ∂π) +
      ∫⁻ a in B ∩ A, ENNReal.ofReal (1 - ∫ b, F.w p a b ∂π) ∂π := by
  simp_rw [F.kernel_apply_set p _ hB]
  have hm : Measurable fun a => ∫⁻ b in B, ENNReal.ofReal (F.w p a b) ∂π :=
    (F.measurable_density p).lintegral_prod_right' (ν := π.restrict B)
  rw [lintegral_add_left hm,setLIntegral_indicator hB]

theorem reversible : (F.kernel p).IsReversible π := by
  intro A B hA hB
  rw [F.flux p hB,F.flux p hA,inter_comm B A]
  congr 1
  rw [lintegral_lintegral_swap (F.measurable_density p).aemeasurable]
  exact lintegral_congr fun b => lintegral_congr fun a => by rw [F.symm p a b]

theorem integral_kernel (a : E) {f : E → ℝ} {C : ℝ}
    (hf : Measurable f) (hb : ∀ b, |f b| ≤ C) :
    (∫ b, f b ∂F.kernel p a) = (∫ b, F.w p a b * f b ∂π) +
      (1 - ∫ b, F.w p a b ∂π) * f a := by
  have hi : Integrable f (F.kernel p a) := .of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun b => by rw [Real.norm_eq_abs]; exact hb b)
  rw [F.kernel_apply p a] at hi ⊢
  rw [integral_add_measure hi.left_of_add_measure hi.right_of_add_measure,
    integral_withDensity_eq_integral_toReal_smul (F.section_measurable p a).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_smul_measure,integral_dirac' _ _ hf.stronglyMeasurable,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (F.mass p a))]
  simp_rw [ENNReal.toReal_ofReal (F.nonneg p a _),smul_eq_mul]

end ParticleReview.Location.Family
