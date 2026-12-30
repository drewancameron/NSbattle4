module

public import ParticleLocationBalance

/-! # Variation of a strict location step

Center the payoff at the seed. The holding mass then contributes zero
and the integrated density difference controls the whole kernel. A set
indicator has oscillation at most one, and a signed unit test at most
two. The estimates include every seed and every strict rank threshold. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Location.Family

section Density
variable {E : Type*} [MeasurableSpace E] {π : Measure E} [IsProbabilityMeasure π]
    (F : Family E π) {f : E → ℝ} {C : ℝ}

theorem integral_centered (p : Gate.Shape) (a : E) (hf : Measurable f)
    (h : ∀ b, |f b - f a| ≤ C) :
    (∫ b, f b ∂F.kernel p a) = f a + ∫ b, F.w p a b * (f b - f a) ∂π := by
  have hb (b) : |f b| ≤ C + |f a| := by
    simpa only [sub_add_cancel] using
      (abs_add_le (f b - f a) (f a)).trans (add_le_add_left (h b) _)
  have hi := F.integrable p a
  have hp := hi.mul_bdd hf.aestronglyMeasurable (ae_of_all _ hb)
  simp_rw [F.integral_kernel p a hf hb,mul_sub (F.w p a _) (f _) (f a)]
  rw [integral_sub hp (hi.mul_const _),integral_mul_const]
  ring

/-- The comparison uses only the largest change relative to the seed. -/
theorem integral_lipschitz (p q : Gate.Shape) (a : E) (hf : Measurable f)
    (h : ∀ b, |f b - f a| ≤ C) :
    |(∫ b, f b ∂F.kernel p a) - (∫ b, f b ∂F.kernel q a)| ≤ C * F.lip * dist p q := by
  have hi (r) : Integrable (fun b => F.w r a b * (f b - f a)) π :=
    (F.integrable r a).mul_bdd (hf.sub measurable_const).aestronglyMeasurable (ae_of_all _ h)
  rw [F.integral_centered p a hf h,F.integral_centered q a hf h,add_sub_add_left_eq_sub,
    ← integral_sub (hi p) (hi q),mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (F.variation p q a)
    ((abs_nonneg _).trans (h a)))
  rw [← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    (((F.integrable p a).sub (F.integrable q a)).abs.const_mul C) (ae_of_all _ fun b => ?_)
  rw [Real.norm_eq_abs,← sub_mul,abs_mul,mul_comm C]
  exact mul_le_mul_of_nonneg_left (h b) (abs_nonneg _)

/-- Total variation in the convention using the supremum over sets. -/
theorem kernel_variation (p q : Gate.Shape) (a : E) {V : Set E} (hV : MeasurableSet V) :
    |(F.kernel p a).real V - (F.kernel q a).real V| ≤ F.lip * dist p q := by
  have ho (b) : |V.indicator (1 : E → ℝ) b - V.indicator (1 : E → ℝ) a| ≤ 1 := by
    by_cases hb : b ∈ V <;> by_cases ha : a ∈ V <;> simp [hb,ha]
  simpa only [integral_indicator_one hV,one_mul] using
    F.integral_lipschitz p q a (measurable_one.indicator hV) ho

end Density

variable {d : ℕ} {M : Model d} (F : Family (Point d) M.prior)

theorem step_lipschitz (p q : Gate.Shape) (a : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) (hb : ∀ y, |f y| ≤ 1) (x : Point d) :
    |refreshStep M (F.kernel p) a f x - refreshStep M (F.kernel q) a f x| ≤
      2 * F.lip * dist p q := by
  let g := fun y => if M.mass y < a then f y else f x
  have hg : Measurable g :=
    Measurable.ite (measurableSet_lt M.measurable_mass measurable_const) hf measurable_const
  have bg (y) : |g y| ≤ 1 := by unfold g; split <;> exact hb _
  exact F.integral_lipschitz p q x hg fun y =>
    (abs_sub _ _).trans ((add_le_add (bg y) (bg x)).trans_eq (by norm_num))

end ParticleReview.Location.Family
