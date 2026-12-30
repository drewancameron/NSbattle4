module

public import ParticleGateKernel
public import ParticleGateDefs

/-! # One strict step under a change of the acceptance filter

Integrating the fresh uniform first writes the strict step of a thinned
proposal as one integral against the original proposal, with the
acceptance probability as an explicit weight. Two filters from one family
then differ by at most twice the Lipschitz constant times the distance of
their frozen vectors, uniformly over the cut and the seed, including a
seed tied at the cut. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Gate
variable {d r : ℕ}

/-- The strict step after averaging over the acceptance uniform. A rejected
trial and a destination failing the strict cut both report the seed. -/
theorem refreshStep_eq (M : Model d) (K : Kernel (Point d) (Point d)) [IsMarkovKernel K]
    (p : Point d → Point d → Mix.Weight) (hp : Measurable (Function.uncurry p)) (a : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (x : Point d) :
    refreshStep M (kernel K p hp) a f x =
      ∫ y, ((p x y : ℝ) * ((if M.mass y < a then f y else f x) - f x) + f x) ∂K x := by
  let g := fun y => if M.mass y < a then f y else f x
  have hg : Measurable g :=
    Measurable.ite (measurableSet_lt M.measurable_mass measurable_const) hf measurable_const
  have bg (y) : |g y| ≤ B := by unfold g; split <;> exact hb _
  have gx : g x = f x := by simp [g]
  have ht := measurable_trial p hp x
  have hi : Integrable (fun w : ℝ × Point d => g (if w.1 < (p x w.2 : ℝ) then w.2 else x))
      (unitDraw.prod (K x)) :=
    .of_bound (hg.comp ht).aestronglyMeasurable B (ae_of_all _ fun _ => bg _)
  unfold refreshStep
  change ∫ y, g y ∂kernel K p hp x = ∫ y, ((p x y : ℝ) * (g y - f x) + f x) ∂K x
  rw [kernel_apply, integral_map ht.aemeasurable hg.aestronglyMeasurable,
    integral_prod_symm _ hi]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change ∫ u, g (if u < (p x y : ℝ) then y else x) ∂unitDraw = (p x y : ℝ) * (g y - f x) + f x
  have he : (fun u : ℝ => g (if u < (p x y : ℝ) then y else x)) =
      fun u => (Iio (p x y : ℝ)).indicator (fun _ => g y - f x) u + f x := by
    funext u
    by_cases hu : u < (p x y : ℝ)
    · simp [hu]
    · simp [hu, gx]
  rw [he, integral_add ((integrable_const _).indicator measurableSet_Iio) (integrable_const _),
    integral_indicator_const _ measurableSet_Iio, integral_const, measureReal_def,
    Mix.coin_true, ENNReal.toReal_ofReal (p x y).2.1, probReal_univ, one_smul, smul_eq_mul]

/-- Changing the frozen vector of the filter moves one strict step by at
most twice the family's Lipschitz constant times the distance. -/
theorem step_lipschitz (M : Model d) (G : FilterFamily (Point d) r)
    (K : Kernel (Point d) (Point d)) [IsMarkovKernel K] (p q : Fin r → Mix.Weight) (a : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (x : Point d) :
    |refreshStep M (kernel K (G.prob p) (G.section_measurable p)) a f x -
      refreshStep M (kernel K (G.prob q) (G.section_measurable q)) a f x| ≤
      (2 * G.bound) * dist p q := by
  let g := fun y => if M.mass y < a then f y else f x
  have hg : Measurable g :=
    Measurable.ite (measurableSet_lt M.measurable_mass measurable_const) hf measurable_const
  have bg (y) : |g y| ≤ 1 := by unfold g; split <;> exact hb _
  have hu (y) : |g y - f x| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (bg y) (hb x)).trans_eq (by norm_num))
  have hc (w : Fin r → Mix.Weight) : Measurable fun y => (G.prob w x y : ℝ) :=
    measurable_subtype_coe.comp (G.section_measurable w).of_uncurry_left
  have hi (w : Fin r → Mix.Weight) :
      Integrable (fun y => (G.prob w x y : ℝ) * (g y - f x) + f x) (K x) := by
    refine .of_bound (((hc w).mul (hg.sub measurable_const)).add
      measurable_const).aestronglyMeasurable 3 (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs]
    have hm : |(G.prob w x y : ℝ) * (g y - f x)| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg (G.prob w x y).2.1]
      exact (mul_le_mul (G.prob w x y).2.2 (hu y) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 2)
    exact (abs_add_le _ _).trans ((add_le_add hm (hb x)).trans_eq (by norm_num))
  rw [refreshStep_eq M K _ _ a hf hb, refreshStep_eq M K _ _ a hf hb]
  change |∫ y, ((G.prob p x y : ℝ) * (g y - f x) + f x) ∂K x -
    ∫ y, ((G.prob q x y : ℝ) * (g y - f x) + f x) ∂K x| ≤ _
  rw [← integral_sub (hi p) (hi q), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 2 * G.bound * dist p q)
    (ae_of_all _ fun y => ?_)).trans_eq (by rw [probReal_univ, mul_one])
  rw [Real.norm_eq_abs, show (G.prob p x y : ℝ) * (g y - f x) + f x -
      ((G.prob q x y : ℝ) * (g y - f x) + f x) =
      ((G.prob p x y : ℝ) - (G.prob q x y : ℝ)) * (g y - f x) by ring, abs_mul]
  exact (mul_le_mul (G.lip p q x y) (hu y) (abs_nonneg _)
    (mul_nonneg G.pos.le dist_nonneg)).trans_eq (by ring)

end ParticleReview.Gate
