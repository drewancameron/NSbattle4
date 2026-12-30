module

public import ParticleConullBase

/-! # One reversible attempt with a continuous mixture weight

The weight is fixed before the attempt. It gives the probability of
choosing the true branch. Both endpoints are allowed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace ParticleReview.Mix

abbrev Weight := Set.Icc (0:ℝ) 1

variable {E : Type*} [MeasurableSpace E]

def kernel (p : Weight) (K : Bool → Kernel E E) : Kernel E E where
  toFun x := ENNReal.ofReal (p : ℝ) • K true x + ENNReal.ofReal (1-(p:ℝ)) • K false x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((K true).measurable_coe hs |>.const_mul _).add
      ((K false).measurable_coe hs |>.const_mul _)

theorem kernel_apply (p : Weight) (K : Bool → Kernel E E) (x : E) :
    kernel p K x = ENNReal.ofReal (p : ℝ) • K true x +
      ENNReal.ofReal (1-(p:ℝ)) • K false x := rfl

theorem markov (p : Weight) (K : Bool → Kernel E E) (h : ∀ b, IsMarkovKernel (K b)) :
    IsMarkovKernel (kernel p K) := by
  let := h true
  let := h false
  refine ⟨fun x => ⟨?_⟩⟩
  simp only [kernel_apply, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add p.2.1 (sub_nonneg.mpr p.2.2), add_sub_cancel, ENNReal.ofReal_one]

theorem reversible (p : Weight) (K : Bool → Kernel E E) {π : Measure E}
    (_hK : ∀ b, IsMarkovKernel (K b)) (h : ∀ b, (K b).IsReversible π) :
    (kernel p K).IsReversible π := by
  intro A B hA hB
  simp only [kernel_apply, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [lintegral_add_left (((K true).measurable_coe hB).const_mul _),
    lintegral_add_left (((K true).measurable_coe hA).const_mul _),
    lintegral_const_mul _ ((K true).measurable_coe hB),
    lintegral_const_mul _ ((K false).measurable_coe hB),
    lintegral_const_mul _ ((K true).measurable_coe hA),
    lintegral_const_mul _ ((K false).measurable_coe hA), h true hA hB, h false hA hB]

end ParticleReview.Mix
