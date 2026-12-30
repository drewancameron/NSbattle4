module

public import ParticleGateStep

/-! # One strict step under an averaged change of the acceptance filter

Two acceptance filters applied to one proposal move a strict step by at
most twice the proposal average of the absolute difference of their
acceptance probabilities at the seed. No pointwise or Lipschitz control of
the filters is used, so the bound applies to a hard gate whose acceptance
probability jumps, provided the proposal rarely lands where the two gates
disagree. The bound is uniform over the cut and holds at every seed,
including a seed tied at the cut. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Hard
variable {d : ℕ}

/-- Changing the acceptance filter moves one strict step by at most twice
the averaged absolute change of the acceptance probability under the
proposal from the seed. -/
theorem step_bound (M : Model d) (K : Kernel (Point d) (Point d)) [IsMarkovKernel K]
    (p q : Point d → Point d → Mix.Weight) (hp : Measurable (Function.uncurry p))
    (hq : Measurable (Function.uncurry q)) (a : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (x : Point d) :
    |refreshStep M (Gate.kernel K p hp) a f x - refreshStep M (Gate.kernel K q hq) a f x| ≤
      2 * ∫ y, |(p x y : ℝ) - (q x y : ℝ)| ∂K x := by
  let g := fun y => if M.mass y < a then f y else f x
  have hg : Measurable g :=
    Measurable.ite (measurableSet_lt M.measurable_mass measurable_const) hf measurable_const
  have bg (y) : |g y| ≤ 1 := by unfold g; split <;> exact hb _
  have hu (y) : |g y - f x| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (bg y) (hb x)).trans_eq (by norm_num))
  have hc (w : Point d → Point d → Mix.Weight) (hw : Measurable (Function.uncurry w)) :
      Measurable fun y => (w x y : ℝ) :=
    measurable_subtype_coe.comp hw.of_uncurry_left
  have hi (w : Point d → Point d → Mix.Weight) (hw : Measurable (Function.uncurry w)) :
      Integrable (fun y => (w x y : ℝ) * (g y - f x) + f x) (K x) := by
    refine .of_bound (((hc w hw).mul (hg.sub measurable_const)).add
      measurable_const).aestronglyMeasurable 3 (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs]
    have hm : |(w x y : ℝ) * (g y - f x)| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg (w x y).2.1]
      exact (mul_le_mul (w x y).2.2 (hu y) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 2)
    exact (abs_add_le _ _).trans ((add_le_add hm (hb x)).trans_eq (by norm_num))
  have hd : Measurable fun y => |(p x y : ℝ) - (q x y : ℝ)| :=
    continuous_abs.measurable.comp ((hc p hp).sub (hc q hq))
  have hdi : Integrable (fun y => |(p x y : ℝ) - (q x y : ℝ)|) (K x) := by
    refine .of_bound hd.aestronglyMeasurable 2 (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (p x y).2.1, abs_of_nonneg (q x y).2.1]
    exact (add_le_add (p x y).2.2 (q x y).2.2).trans_eq (by norm_num)
  rw [Gate.refreshStep_eq M K p hp a hf hb, Gate.refreshStep_eq M K q hq a hf hb]
  change |∫ y, ((p x y : ℝ) * (g y - f x) + f x) ∂K x -
    ∫ y, ((q x y : ℝ) * (g y - f x) + f x) ∂K x| ≤ _
  rw [← integral_sub (hi p hp) (hi q hq), ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hdi.const_mul 2) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, show (p x y : ℝ) * (g y - f x) + f x -
      ((q x y : ℝ) * (g y - f x) + f x) =
      ((p x y : ℝ) - (q x y : ℝ)) * (g y - f x) by ring, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hu y) (abs_nonneg _)).trans_eq (mul_comm _ _)

end ParticleReview.Hard
