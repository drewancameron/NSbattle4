module

public import ParticleLocationStep
public import ParticleConullKernel
public import ParticleGateTracking

/-! # Strict physical products of location proposals

For two continuation values differing by at most b, truncate the lower
comparison at 1−b. Its oscillation costs at most 1−b times the one-step
variation. Iteration gives the bound 1−(1−e)^T for a one-step error e
capped at one. The presentations can depend on the shape. Their rank
functions agree at every seed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Location
open Menu
variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {π : Measure E} [IsProbabilityMeasure π] {z : E → ℝ}

private theorem mean_mem (μ : Measure E) [IsProbabilityMeasure μ] {u : E → ℝ}
    (bu : ∀ y, u y ∈ Icc (0:ℝ) 1) : (∫ y, u y ∂μ) ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun y => (bu y).1),(le_abs_self _).trans ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun y => ?_)).trans_eq
    (by rw [probReal_univ,mul_one])
  rw [Real.norm_eq_abs,abs_of_nonneg (bu y).1]
  exact (bu y).2

variable (F : Family E π)

private theorem mean_diff (p q : Gate.Shape) (x : E) {u v : E → ℝ}
    (hu : Measurable u) (hv : Measurable v)
    (bu : ∀ y, u y ∈ Icc (0:ℝ) 1) (bv : ∀ y, v y ∈ Icc (0:ℝ) 1)
    {b : ℝ} (hb : b ≤ 1) (h : ∀ y, u y - v y ≤ b) :
    (∫ y, u y ∂F.kernel p x) - (∫ y, v y ∂F.kernel q x) ≤
      b + (1-b) * min 1 (F.lip * dist p q) := by
  rcases le_total 1 (F.lip * dist p q) with he | he
  · rw [min_eq_left he,mul_one,add_sub_cancel]
    exact (sub_le_self _ (mean_mem (F.kernel q x) bv).1).trans (mean_mem _ bu).2
  rw [min_eq_right he]
  let w := fun y => min (v y) (1-b)
  have hw : Measurable w := hv.min measurable_const
  have hw₀ (y) : 0 ≤ w y := le_min (bv y).1 (sub_nonneg.mpr hb)
  have hw₁ (y) : w y ≤ 1-b := min_le_right _ _
  have ho (y) : |w y - w x| ≤ 1-b := abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (hw₀ x)).trans (hw₁ y),(sub_le_self _ (hw₀ y)).trans (hw₁ x)⟩
  have hd := (le_abs_self _).trans (F.integral_lipschitz p q x hw ho)
  have hi (r) : Integrable w (F.kernel r x) := by
    refine .of_bound hw.aestronglyMeasurable (1-b) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hw₀ y)]
    exact hw₁ y
  have h₁ : (∫ y, u y ∂F.kernel p x) ≤ b + ∫ y, w y ∂F.kernel p x := by
    have ht : ∀ y, u y ≤ b + w y := by
      intro y
      unfold w
      rw [min_def]
      split <;> linarith only [h y,(bu y).2]
    have iu : Integrable u (F.kernel p x) := by
      refine .of_bound hu.aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs,abs_of_nonneg (bu y).1]
      exact (bu y).2
    have hx := integral_mono iu ((integrable_const b).add (hi p)) ht
    simpa only [Pi.add_apply,integral_add (integrable_const b) (hi p),integral_const,
      probReal_univ,one_smul] using hx
  have iv : Integrable v (F.kernel q x) := by
    refine .of_bound hv.aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (bv y).1]
    exact (bv y).2
  have h₂ := integral_mono (hi q) iv (show w ≤ v from fun _ => min_le_left _ _)
  linarith only [hd,h₁,h₂]

private theorem step_good {S : RefreshSchedule M} (P : Conull.Presentation S E)
    (R : Kernel E E) [IsMarkovKernel R] (a : ℝ) {u : E → ℝ}
    (hu : Measurable u) (bu : ∀ y, u y ∈ Icc (0:ℝ) 1) :
    Measurable (P.targetStep R a u) ∧ ∀ y, P.targetStep R a u y ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact (P.measurable_targetStep_param R (a := fun _ : Unit => a) measurable_const
      (f := fun _ => u) (hu.comp measurable_snd)).comp
      ((measurable_const (a := ())).prodMk measurable_id)
  · intro y
    unfold Conull.Presentation.targetStep
    apply mean_mem
    intro t
    split <;> exact bu _

variable (D : Lift M π z (fun p _ => F.kernel p))

/-- The physical strict walk at the indicated parameter. -/
def product (p : Gate.Shape) : ℝ → (E → ℝ) → E → ℝ :=
  (D.presentation p).targetProduct (fun _ => F.kernel p)

private theorem step_diff (p q : Gate.Shape) (a : ℝ) {u v : E → ℝ}
    (hu : Measurable u) (hv : Measurable v)
    (bu : ∀ y, u y ∈ Icc (0:ℝ) 1) (bv : ∀ y, v y ∈ Icc (0:ℝ) 1)
    {b : ℝ} (hb : b ≤ 1) (h : ∀ y, |u y - v y| ≤ b) (x : E) :
    |(D.presentation p).targetStep (F.kernel p) a u x -
      (D.presentation q).targetStep (F.kernel q) a v x| ≤
        b + (1-b) * min 1 (F.lip * dist p q) := by
  let g := fun (f : E → ℝ) y => if z y < a then f y else f x
  have hm {f} (hf : Measurable f) : Measurable (g f) :=
    Measurable.ite (measurableSet_lt D.vector_measurable_rank measurable_const) hf measurable_const
  have hg {f} (bf : ∀ y, f y ∈ Icc (0:ℝ) 1) (y) : g f y ∈ Icc (0:ℝ) 1 := by
    unfold g
    split <;> exact bf _
  have hd (y) : |g u y - g v y| ≤ b := by unfold g; split <;> exact h _
  simp only [Conull.Presentation.targetStep,D.rank_eq]
  refine abs_sub_le_iff.mpr ⟨mean_diff F p q x (hm hu) (hm hv) (hg bu) (hg bv)
    hb (fun y => (abs_sub_le_iff.mp (hd y)).1),?_⟩
  rw [dist_comm p q]
  exact mean_diff F q p x (hm hv) (hm hu) (hg bv) (hg bu)
    hb (fun y => (abs_sub_le_iff.mp (hd y)).2)

/-- A common cutoff may depend on the seed and both fitted matrices. -/
theorem product_bound (p q : Gate.Shape) (a : ℝ) {u : E → ℝ}
    (hu : Measurable u) (bu : ∀ y, u y ∈ Icc (0:ℝ) 1) (x : E) :
    |product F D p a u x - product F D q a u x| ≤
      1 - (1 - min 1 (F.lip * dist p q))^M.T := by
  let W (r : Gate.Shape) (l : List (Fin M.T)) :=
    l.foldr (fun _ v => (D.presentation r).targetStep (F.kernel r) a v) u
  have good (r) (l : List (Fin M.T)) : Measurable (W r l) ∧ ∀ y, W r l y ∈ Icc (0:ℝ) 1 := by
    induction l with
    | nil => exact ⟨hu,bu⟩
    | cons j l ih => exact step_good (D.presentation r) (F.kernel r) a ih.1 ih.2
  let e := min 1 (F.lip * dist p q)
  have hd (l : List (Fin M.T)) : ∀ y, |W p l y - W q l y| ≤ 1 - (1-e)^l.length := by
    induction l with
    | nil => simp [W]
    | cons j l ih =>
      intro y
      have hb : 1 - (1-e)^l.length ≤ 1 :=
        sub_le_self _ (pow_nonneg (sub_nonneg.mpr (min_le_left _ _)) _)
      refine (step_diff F D p q a (good p l).1 (good q l).1 (good p l).2 (good q l).2
        hb ih y).trans_eq ?_
      rw [List.length_cons,pow_succ]
      unfold e
      ring
  have h := hd (List.finRange M.T) x
  rw [List.length_finRange] at h
  exact h

theorem product_lipschitz (p q : Gate.Shape) (a : ℝ) {u : E → ℝ}
    (hu : Measurable u) (bu : ∀ y, u y ∈ Icc (0:ℝ) 1) (x : E) :
    |product F D p a u x - product F D q a u x| ≤ M.T * F.lip * dist p q := by
  refine (product_bound F D p q a hu bu x).trans ?_
  have he : min 1 (F.lip * dist p q) ≤ 1 := min_le_left _ _
  have h := one_add_mul_le_pow (a := -min 1 (F.lip * dist p q)) (by linarith only [he]) M.T
  rw [← sub_eq_add_neg] at h
  linarith only [h,mul_le_mul_of_nonneg_left (min_le_right 1 (F.lip * dist p q))
    (Nat.cast_nonneg M.T : (0:ℝ) ≤ M.T)]

end ParticleReview.Location
