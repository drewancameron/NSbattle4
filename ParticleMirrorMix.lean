module

public import ParticleScaleKernel
public import RefreshPriorRedraw

/-! # Adding an independent prior proposal at each attempt

The mixture precedes the strict cut. The old attempt has probability
1−ε. An independent prior draw has probability ε and is subject to
the same strict destination test. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {ε : ℝ}

def redrawKernel (ε : ℝ) (i : Fin M.T) : Kernel (Point d) (Point d) where
  toFun x := ENNReal.ofReal (1-ε) • S.kernel i x + ENNReal.ofReal ε • M.prior
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul]
    exact (measurable_const.mul ((S.kernel i).measurable_coe hA)).add measurable_const

theorem redrawKernel_markov (hε : ε ∈ Ioo (0:ℝ) 1) (i : Fin M.T) :
    IsMarkovKernel (redrawKernel S ε i) := by
  have := S.markov i
  constructor
  intro x
  constructor
  change (ENNReal.ofReal (1-ε) • S.kernel i x + ENNReal.ofReal ε • M.prior) univ = 1
  rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,measure_univ,measure_univ,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one,← ENNReal.ofReal_add (sub_nonneg.mpr hε.2.le) hε.1.le,
    sub_add_cancel,ENNReal.ofReal_one]

def redrawMix (hε : ε ∈ Ioo (0:ℝ) 1) : RefreshSchedule M :=
  RefreshSchedule.ofKernels M (redrawKernel S ε) (redrawKernel_markov S hε)

theorem redrawMix_reversible (hε : ε ∈ Ioo (0:ℝ) 1) (hr : S.Reversible) :
    (redrawMix S hε).Reversible := by
  intro i A B hA hB
  have he x U : redrawKernel S ε i x U =
      ENNReal.ofReal (1-ε) * S.kernel i x U + ENNReal.ofReal ε * M.prior U := rfl
  change (∫⁻ x in A, redrawKernel S ε i x B ∂M.prior) =
    ∫⁻ x in B, redrawKernel S ε i x A ∂M.prior
  simp_rw [he]
  rw [lintegral_add_right _ (measurable_const (a := ENNReal.ofReal ε * M.prior B)),
    lintegral_add_right _ (measurable_const (a := ENNReal.ofReal ε * M.prior A)),
    lintegral_const_mul _ ((S.kernel i).measurable_coe hB),
    lintegral_const_mul _ ((S.kernel i).measurable_coe hA),
    setLIntegral_const,setLIntegral_const,hr i hA hB,mul_right_comm (ENNReal.ofReal ε)]

theorem redrawMixStep (hε : ε ∈ Ioo (0:ℝ) 1) (i : Fin M.T) (a : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) (x : Point d) :
    refreshStep M (redrawKernel S ε i) a f x =
      (1-ε) * refreshStep M (S.kernel i) a f x +
        ε * refreshStep M (Kernel.const (Point d) M.prior) a f x := by
  have := S.markov i
  let g y := if M.mass y < a then f y else f x
  have hg : Measurable g :=
    Measurable.ite (measurableSet_lt M.measurable_mass measurable_const) hf measurable_const
  have hi (μ : Measure (Point d)) [IsProbabilityMeasure μ] : Integrable g μ :=
    .of_bound hg.aestronglyMeasurable C (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; unfold g; split <;> exact hb _)
  change (∫ y, g y ∂(ENNReal.ofReal (1-ε) • S.kernel i x + ENNReal.ofReal ε • M.prior)) =
    (1-ε) * (∫ y, g y ∂S.kernel i x) + ε * ∫ y, g y ∂M.prior
  rw [integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)
    ((hi _).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hε.2.le),ENNReal.toReal_ofReal hε.1.le,
    smul_eq_mul,smul_eq_mul]

/-- The common fraction on a fixed interval is ε times its terminal mass. -/
theorem redrawMix_minorizes (hε : ε ∈ Ioo (0:ℝ) 1) {b s : ℝ} (hs : s ∈ Icc 0 b) :
    ∀ R ∈ (redrawMix S hε).moves, ScaleMinorizes M s R (ε * r b) := by
  intro R hR
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hR
  intro f hf hn x _
  obtain ⟨C,hC⟩ := hf.bound
  change _ ≤ refreshStep M (redrawKernel S ε i) _ _ _
  rw [redrawMixStep S hε i _ hf.meas hC,RefreshSchedule.priorRedraw_step M hs.1 hf.meas hC]
  have hm : 0 ≤ fluidLiveMean M s f := by
    apply div_nonneg _ (Real.exp_pos _).le
    refine integral_nonneg fun y => ?_
    unfold cutTest
    split
    · exact hn _
    · exact le_rfl
  have hg : 0 ≤ refreshStep M (S.kernel i) (r s) f x :=
    integral_nonneg fun y => by split <;> exact hn _
  apply le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr hε.2.le) hg)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hε.1.le
  exact le_add_of_nonneg_of_le (mul_nonneg
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1))) (hn x))
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hs.2)) hm)

/-- At a single time the fresh fraction is ε times the current mass. -/
theorem redrawMix_minorizes_at (hε : ε ∈ Ioo (0:ℝ) 1) {s : ℝ} (hs : 0 ≤ s) :
    ∀ R ∈ (redrawMix S hε).moves, ScaleMinorizes M s R (ε * r s) :=
  redrawMix_minorizes S hε ⟨hs,le_rfl⟩

end ParticleReview
