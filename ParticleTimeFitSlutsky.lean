module

public import ParticleTimePilotRows
import StoppingPath
import Mathlib.Probability.HasLaw
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Slutsky evaluation with an auxiliary normed fit on the same row

The auxiliary variable takes values in any second countable normed group
with its Borel sets, for example `ℝ × ℝ × ℝ`. Its convergence in
probability to a constant is stated on the filter `probabilityRows`.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- A continuous function of a weakly convergent real statistic and a
consistent auxiliary fit on the same row converges in distribution. -/
theorem time_fit_slutsky {A : Type} [NormedAddCommGroup A] [MeasurableSpace A]
    [SecondCountableTopology A] [BorelSpace A] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : ∀ n, Noise M.toSamplerData n → ℝ} {Y : ∀ n, Noise M.toSamplerData n → A} {c : A}
    {g : ℝ × A → ℝ} (hg : Continuous g)
    (hX : TendstoInDistribution X atTop id (runLaw M.toSamplerData) Q)
    (hm : ∀ n, Measurable (Y n))
    (ht : Tendsto (fun z => Y z.1 z.2) (probabilityRows M) (𝓝 c)) :
    TendstoInDistribution (fun n ω => g (X n ω, Y n ω)) atTop (fun t => g (t,c))
      (runLaw M.toSamplerData) Q := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at ht
  have hc := (probabilityRows_iff M).1 ht
  let μ := runLaw M.toSamplerData
  let P := Measure.infinitePi μ
  have he (n : ℕ) : HasLaw (Function.eval n) (μ n) P :=
    (measurePreserving_eval_infinitePi μ n).hasLaw
  have hX' : TendstoInDistribution (fun n ω => X n (ω n)) atTop id (fun _ => P) Q := by
    refine ⟨fun n => ((hasLaw_map (hX.forall_aemeasurable n)).fun_comp (he n)).aemeasurable,
      hX.aemeasurable_limit, ?_⟩
    apply hX.tendsto.congr
    intro n
    exact Subtype.ext ((hasLaw_map (hX.forall_aemeasurable n)).fun_comp (he n)).map_eq.symm
  have hc' : TendstoInMeasure P (fun n ω => Y n (ω n)) atTop (fun _ => c) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    apply (hc ε hε).congr
    intro n
    simp only [sub_zero, abs_norm]
    exact ((he n).measure_eq (measurableSet_le measurable_const
      ((hm n).sub_const c).norm)).symm
  have hjoint := hX'.continuous_comp_prodMk_of_tendstoInMeasure_const hg hc'
    (fun n => ((hm n).comp (measurable_pi_apply n)).aemeasurable)
  have hmeas (n : ℕ) := hg.measurable.comp_aemeasurable
    ((hX.forall_aemeasurable n).prodMk (hm n).aemeasurable)
  refine ⟨hmeas, hjoint.aemeasurable_limit, hjoint.tendsto.congr fun n => ?_⟩
  exact Subtype.ext ((hasLaw_map (hmeas n)).comp (he n)).map_eq

end ParticleReview.Shrinking
