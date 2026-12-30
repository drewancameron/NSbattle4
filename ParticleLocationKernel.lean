module

public import ParticleLocationDefs

/-! # Physical jump kernel for a symmetric density

At every seed we add the unused jump mass at the seed. A density can
exceed one, so the mass of this atom comes from a single integral over
all proposed destinations. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Location.Family

variable {E : Type*} [MeasurableSpace E] {π : Measure E} [IsProbabilityMeasure π]
  (F : Family E π)

def law (p : Gate.Shape) (a : E) : Measure E :=
  π.withDensity (fun b => ENNReal.ofReal (F.w p a b)) +
    ENNReal.ofReal (1 - ∫ b, F.w p a b ∂π) • Measure.dirac a

theorem measurable_law {V : Set E} (hV : MeasurableSet V) :
    Measurable fun z : Gate.Shape × E => F.law z.1 z.2 V := by
  have hw : Measurable fun z : (Gate.Shape × E) × E => F.w z.1.1 z.1.2 z.2 :=
    F.measurable.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  simp only [law,Measure.add_apply,withDensity_apply _ hV,Measure.smul_apply,smul_eq_mul]
  refine (hw.ennreal_ofReal.lintegral_prod_right' (ν := π.restrict V)).add ?_
  exact (measurable_const.sub (hw.stronglyMeasurable.integral_prod_right'
    (ν := π)).measurable).ennreal_ofReal.mul
      ((Measure.measurable_coe hV).comp (Measure.measurable_dirac.comp measurable_snd))

theorem measurable_uncurry_law : Measurable (Function.uncurry F.law) :=
  Measure.measurable_of_measurable_coe (Function.uncurry F.law) fun _ hV => F.measurable_law hV

def kernel (p : Gate.Shape) : Kernel E E where
  toFun := F.law p
  measurable' := F.measurable_uncurry_law.of_uncurry_left

theorem measurable_kernel {V : Set E} (hV : MeasurableSet V) :
    Measurable fun z : Gate.Shape × E => F.kernel z.1 z.2 V :=
  F.measurable_law hV

variable (p : Gate.Shape) (a : E)

theorem kernel_apply :
    F.kernel p a = π.withDensity (fun b => ENNReal.ofReal (F.w p a b)) +
      ENNReal.ofReal (1 - ∫ b, F.w p a b ∂π) • Measure.dirac a := rfl

theorem kernel_apply_set {V : Set E} (hV : MeasurableSet V) :
    F.kernel p a V = (∫⁻ b in V, ENNReal.ofReal (F.w p a b) ∂π) +
      V.indicator (fun x => ENNReal.ofReal (1 - ∫ b, F.w p x b ∂π)) a := by
  rw [kernel_apply,Measure.add_apply,withDensity_apply _ hV,
    Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ hV]
  by_cases ha : a ∈ V <;> simp [ha]

omit [IsProbabilityMeasure π] in
theorem mass_nonneg : 0 ≤ ∫ b, F.w p a b ∂π :=
  integral_nonneg (F.nonneg p a)

instance markov : IsMarkovKernel (F.kernel p) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [kernel_apply_set _ _ _ MeasurableSet.univ,indicator_of_mem (mem_univ _),
    Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal (F.integrable p x)
      (ae_of_all _ (F.nonneg p x)),
    ← ENNReal.ofReal_add (F.mass_nonneg p x) (sub_nonneg.mpr (F.mass p x)),
    add_sub_cancel,ENNReal.ofReal_one]

/-- Common envelope for every parameter and every seed. -/
theorem kernel_le :
    F.kernel p a ≤ ENNReal.ofReal F.bound • π + Measure.dirac a := by
  rw [kernel_apply,← withDensity_const (μ := π) (ENNReal.ofReal F.bound)]
  refine add_le_add (withDensity_mono (ae_of_all _ fun b => ENNReal.ofReal_le_ofReal
    (F.le p a b))) ?_
  apply Measure.le_iff.mpr
  intro V _
  rw [Measure.smul_apply,smul_eq_mul]
  exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (sub_le_self _ (F.mass_nonneg p a)))

end ParticleReview.Location.Family
