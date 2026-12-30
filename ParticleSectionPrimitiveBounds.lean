module

public import ParticleSectionBackward
public import ParticleSectionGrid

/-! # Operations on jointly measurable section tests

Integrating a bounded test towards a fixed horizon gives a uniformly
Lipschitz primitive. A masked section move preserves joint measurability
and contracts the uniform distance, including the null-section branch.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace ParticleReview.Growing
open Pool

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    {B : ℝ → X → ℝ} {C L : ℝ}

theorem measurable_sectionPrimitive (hB : Measurable (Function.uncurry B)) (H : ℝ) :
    Measurable (Function.uncurry (sectionPrimitive B H)) := by
  have hi (a b : ℝ × X → ℝ) (ha : Measurable a) (hb : Measurable b) :
      Measurable (fun p : ℝ × X => ∫ t in Ioc (a p) (b p), B t p.2) := by
    have hm : Measurable (fun q : (ℝ × X) × ℝ =>
        (Ioc (a q.1) (b q.1)).indicator (fun t => B t q.1.2) q.2) :=
      (hB.comp (measurable_snd.prodMk measurable_fst.snd)).indicator
        ((measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
          (measurableSet_le measurable_snd (hb.comp measurable_fst)))
    simp_rw [← integral_indicator measurableSet_Ioc]
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  exact (hi Prod.fst (fun _ => H) measurable_fst measurable_const).sub
    (hi (fun _ => H) Prod.fst measurable_const measurable_fst)

theorem sectionPrimitive_integrable (hB : Measurable (Function.uncurry B))
    (hb : ∀ s x, |B s x| ≤ C) (s t : ℝ) (x : X) :
    IntervalIntegrable (fun u => B u x) volume s t := by
  rw [intervalIntegrable_iff, uIoc]
  exact Integrable.of_bound hB.of_uncurry_right.aestronglyMeasurable C (ae_of_all _ fun u => hb u x)

omit [MeasurableSpace X] in
theorem abs_sectionPrimitive (hb : ∀ s x, |B s x| ≤ C) (H s : ℝ) (x : X) :
    |sectionPrimitive B H s x| ≤ C * |H - s| :=
  intervalIntegral.norm_integral_le_of_norm_le_const (f := fun u => B u x) (fun u _ => hb u x)

theorem sectionPrimitive_lipschitz (hB : Measurable (Function.uncurry B))
    (hb : ∀ s x, |B s x| ≤ C) (H s t : ℝ) (x : X) :
    |sectionPrimitive B H s x - sectionPrimitive B H t x| ≤ C * |s - t| := by
  have hi := sectionPrimitive_integrable hB hb
  unfold sectionPrimitive
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi s t x) (hi t H x),
    add_sub_cancel_right,abs_sub_comm s]
  exact abs_sectionPrimitive hb t s x

variable (D : Kernel X W) (Q : Kernel W X) [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f g : X → ℝ}

theorem measurable_maskedStep_param (hz : Measurable z) {a : ℝ → ℝ} (ha : Measurable a)
    (hB : Measurable (Function.uncurry B)) :
    Measurable (fun p : ℝ × X => maskedStep D Q z (a p.1) (B p.1) p.2) := by
  have hn {G : ℝ → X → ℝ} (hg : Measurable (Function.uncurry G)) :
      Measurable (fun u : (ℝ × X) × W =>
        ∫ y, if z y < a u.1.1 then G u.1.1 y else 0 ∂Q u.2) := by
    have hm : Measurable (fun v : ((ℝ × X) × W) × X =>
        if z v.2 < a v.1.1.1 then G v.1.1.1 v.2 else 0) :=
      Measurable.ite (measurableSet_lt (hz.comp measurable_snd) (ha.comp measurable_fst.fst.fst))
        (hg.comp (measurable_fst.fst.fst.prodMk measurable_snd)) measurable_const
    exact (hm.stronglyMeasurable.integral_kernel_prod_right'
      (κ := Q.comap Prod.snd measurable_snd)).measurable
  have hm : Measurable (fun u : (ℝ × X) × W => mass (Q u.2) z (a u.1.1)) :=
    hn (G := fun _ _ => 1) measurable_const
  have hc : Measurable (fun u : (ℝ × X) × W =>
      sectionMean (Q u.2) z (a u.1.1) (B u.1.1) u.1.2) :=
    Measurable.ite (measurableSet_eq_fun hm measurable_const)
      (hB.comp measurable_fst) ((hn hB).div hm)
  exact Measurable.ite (measurableSet_lt (hz.comp measurable_snd) (ha.comp measurable_fst))
    (hc.stronglyMeasurable.integral_kernel_prod_right'
      (κ := D.comap Prod.snd measurable_snd)).measurable measurable_const

theorem abs_maskedStep_le (hz : Measurable z) (a : ℝ) (hb : ∀ x, |f x| ≤ C) (x : X) :
    |maskedStep D Q z a f x| ≤ C := by
  unfold maskedStep
  split
  · exact abs_expect_le (D x) fun w => abs_sectionMean_le (Q w) hz hb a x
  · rw [abs_zero]
    exact (abs_nonneg _).trans (hb x)

theorem maskedStep_sub (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ C)
    (hg : Measurable g) (hc : ∀ x, |g x| ≤ L) (a : ℝ) (x : X) :
    maskedStep D Q z a f x - maskedStep D Q z a g x =
      maskedStep D Q z a (fun y => f y - g y) x := by
  have hi {u : X → ℝ} {R : ℝ} (hu : Measurable u) (hR : ∀ y, |u y| ≤ R) :
      Integrable (fun w => sectionMean (Q w) z a u x) (D x) :=
    .of_bound ((measurable_sectionMean Q hz hu a).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable R
      (ae_of_all _ fun w => abs_sectionMean_le (Q w) hz hR a x)
  unfold maskedStep
  split
  · unfold sectionStep
    rw [← integral_sub (hi hf hb) (hi hg hc)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    have hj {u : X → ℝ} {R : ℝ} (hu : Measurable u) (hR : ∀ y, |u y| ≤ R) :
        Integrable (fun y => if z y < a then u y else 0) (Q w) :=
      (Integrable.of_bound hu.aestronglyMeasurable R (ae_of_all (Q w) hR)).indicator
        (measurableSet_lt hz measurable_const)
    unfold sectionMean
    dsimp only
    split
    · rfl
    rw [← sub_div, ← integral_sub (hj hf hb) (hj hg hc)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : z y < a <;> simp [hy]
  · exact sub_zero _

end ParticleReview.Growing
