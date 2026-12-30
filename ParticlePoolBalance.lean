module

public import ParticlePoolAverage
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Detailed balance of the finite pool on a strict cut, by an actual swap

The seed and the `m` candidates are placed in one tuple `w : Fin (m + 1) → X`
with seed `w 0` and candidates `w j.succ`.  Under the product law all `m + 1`
coordinates are iid.  The term selecting candidate `i` requires both endpoints
to pass.  Exchanging coordinates `0` and `i.succ` preserves the product law and,
on that event, the number of passing indices.  The term keeping the seed is
symmetric.  No closed formula for `op` is used. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace ParticleReview.Pool

variable {X : Type} {m : ℕ} {z f g : X → ℝ} {a B C : ℝ}

/-- Number of eligible indices in the joint tuple.  The seed `w 0` always has
one vote, including on the boundary.  Tied candidates count once per index. -/
def votes (z : X → ℝ) (a : ℝ) (w : Fin (m + 1) → X) : ℝ :=
  1 + ∑ j : Fin m, if z (w j.succ) < a then (1 : ℝ) else 0

/-- The seed index is selected and the seed lies in the strict cut. -/
def stay (z : X → ℝ) (a : ℝ) (f g : X → ℝ) (w : Fin (m + 1) → X) : ℝ :=
  (if z (w 0) < a then g (w 0) * f (w 0) else 0) / votes z a w

/-- Candidate index `i` is selected.  Both the seed and the candidate pass. -/
def move (z : X → ℝ) (a : ℝ) (i : Fin m) (f g : X → ℝ) (w : Fin (m + 1) → X) : ℝ :=
  (if z (w 0) < a ∧ z (w i.succ) < a then g (w 0) * f (w i.succ) else 0) / votes z a w

/-- Integrand of the balance form on seed times pool. -/
def joint (z : X → ℝ) (a : ℝ) (f g : X → ℝ) (p : X × (Fin m → X)) : ℝ :=
  if z p.1 < a then g p.1 * avg z a f p.1 p.2 else 0

theorem one_le_votes (z : X → ℝ) (a : ℝ) (w : Fin (m + 1) → X) : 1 ≤ votes z a w :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl)

theorem abs_div_votes_le (z : X → ℝ) (a n : ℝ) (w : Fin (m + 1) → X) :
    |n / votes z a w| ≤ |n| := by
  rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one (one_le_votes z a w))]
  exact div_le_self (abs_nonneg _) (one_le_votes z a w)

theorem stay_comm (z : X → ℝ) (a : ℝ) (f g : X → ℝ) (w : Fin (m + 1) → X) :
    stay z a f g w = stay z a g f w := by
  unfold stay
  rw [mul_comm]

/-- Pointwise split of the cut-weighted pool average into the seed term and
one term for each candidate index. -/
theorem joint_eq (z : X → ℝ) (a : ℝ) (f g : X → ℝ) (w : Fin (m + 1) → X) :
    joint z a f g (w 0, fun j => w j.succ) = stay z a f g w + ∑ i, move z a i f g w := by
  show (if z (w 0) < a then g (w 0) * avg z a f (w 0) (fun j => w j.succ) else 0) = _
  simp only [stay, move, avg, votes]
  rw [← Finset.sum_div, ← add_div]
  by_cases hx : z (w 0) < a
  · simp only [hx, ite_true, true_and]
    rw [← mul_div_assoc, mul_add, Finset.mul_sum]
    simp only [mul_ite, mul_zero]
  · simp [hx]

theorem abs_stay_le (hbf : ∀ x, |f x| ≤ B) (hbg : ∀ x, |g x| ≤ C)
    (w : Fin (m + 1) → X) : |stay z a f g w| ≤ C * B := by
  unfold stay
  refine (abs_div_votes_le z a _ w).trans ?_
  have hC := (abs_nonneg _).trans (hbg (w 0))
  have hB := (abs_nonneg _).trans (hbf (w 0))
  by_cases h : z (w 0) < a
  · rw [ite_eq_left h, abs_mul]
    exact mul_le_mul (hbg _) (hbf _) (abs_nonneg _) hC
  · rw [ite_eq_right h, abs_zero]
    exact mul_nonneg hC hB

theorem abs_move_le (hbf : ∀ x, |f x| ≤ B) (hbg : ∀ x, |g x| ≤ C) (i : Fin m)
    (w : Fin (m + 1) → X) : |move z a i f g w| ≤ C * B := by
  unfold move
  refine (abs_div_votes_le z a _ w).trans ?_
  have hC := (abs_nonneg _).trans (hbg (w 0))
  have hB := (abs_nonneg _).trans (hbf (w 0))
  by_cases h : z (w 0) < a ∧ z (w i.succ) < a
  · rw [ite_eq_left h, abs_mul]
    exact mul_le_mul (hbg _) (hbf _) (abs_nonneg _) hC
  · rw [ite_eq_right h, abs_zero]
    exact mul_nonneg hC hB

theorem abs_joint_le (hbf : ∀ x, |f x| ≤ B) (hbg : ∀ x, |g x| ≤ C)
    (p : X × (Fin m → X)) : |joint z a f g p| ≤ C * B := by
  unfold joint
  have hC := (abs_nonneg _).trans (hbg p.1)
  have hB := (abs_nonneg _).trans (hbf p.1)
  by_cases h : z p.1 < a
  · rw [ite_eq_left h, abs_mul]
    exact mul_le_mul (hbg _) (abs_avg_le z a hbf _ _) (abs_nonneg _) hC
  · rw [ite_eq_right h, abs_zero]
    exact mul_nonneg hC hB

variable [MeasurableSpace X]

/-- Exchange the seed coordinate with candidate `i`. -/
def swapAt (i : Fin m) : (Fin (m + 1) → X) ≃ᵐ (Fin (m + 1) → X) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => X) (Equiv.swap 0 i.succ)

theorem swapAt_apply (i : Fin m) (w : Fin (m + 1) → X) (k : Fin (m + 1)) :
    swapAt i w k = w (Equiv.swap 0 i.succ k) := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply (Equiv.swap 0 i.succ)
    (β := fun _ : Fin (m + 1) => X) w (Equiv.swap 0 i.succ k)
  rw [Equiv.swap_apply_self] at h
  exact h

/-- Splitting the joint tuple into seed and pool. -/
theorem split_apply (w : Fin (m + 1) → X) :
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) 0 w =
      (w 0, fun j => w j.succ) :=
  rfl

/-- With both endpoints in the strict cut the swap preserves the vote count,
so the candidate term changes only by exchanging the two tests.  If either
endpoint fails, both sides vanish.  A candidate tied with the seed is a
distinct index and is covered. -/
theorem move_swapAt (z : X → ℝ) (a : ℝ) (i : Fin m) (f g : X → ℝ)
    (w : Fin (m + 1) → X) :
    move z a i f g (swapAt i w) = move z a i g f w := by
  have h0 : swapAt i w 0 = w i.succ := by rw [swapAt_apply, Equiv.swap_apply_left]
  have hi : swapAt i w i.succ = w 0 := by rw [swapAt_apply, Equiv.swap_apply_right]
  unfold move
  rw [h0, hi]
  by_cases hp : z (w 0) < a ∧ z (w i.succ) < a
  · have hv : votes z a (swapAt i w) = votes z a w := by
      unfold votes
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · rw [hj, hi, ite_eq_left hp.1, ite_eq_left hp.2]
      · rw [swapAt_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j)
          (fun h => hj (Fin.succ_injective _ h))]
    rw [hv, ite_eq_left hp, ite_eq_left hp.symm, mul_comm]
  · rw [ite_eq_right hp, ite_eq_right (fun h => hp h.symm), zero_div, zero_div]

theorem measurableSet_pass (hz : Measurable z) (a : ℝ) (k : Fin (m + 1)) :
    MeasurableSet {w : Fin (m + 1) → X | z (w k) < a} :=
  measurableSet_lt (hz.comp (measurable_pi_apply k)) measurable_const

theorem measurable_votes (hz : Measurable z) (a : ℝ) :
    Measurable (votes (m := m) z a) := by
  show Measurable fun w : Fin (m + 1) → X =>
    (1 : ℝ) + ∑ j : Fin m, if z (w j.succ) < a then (1 : ℝ) else 0
  exact measurable_const.add (Finset.measurable_fun_sum _ fun j _ =>
    Measurable.ite (measurableSet_pass hz a j.succ) measurable_const measurable_const)

theorem measurable_stay (hz : Measurable z) (hf : Measurable f) (hg : Measurable g)
    (a : ℝ) : Measurable (stay (m := m) z a f g) := by
  show Measurable fun w : Fin (m + 1) → X =>
    (if z (w 0) < a then g (w 0) * f (w 0) else 0) / votes z a w
  exact Measurable.div (Measurable.ite (measurableSet_pass hz a 0)
    ((hg.comp (measurable_pi_apply 0)).mul (hf.comp (measurable_pi_apply 0)))
    measurable_const) (measurable_votes hz a)

theorem measurable_move (hz : Measurable z) (hf : Measurable f) (hg : Measurable g)
    (a : ℝ) (i : Fin m) : Measurable (move z a i f g) := by
  have hp : MeasurableSet {w : Fin (m + 1) → X | z (w 0) < a ∧ z (w i.succ) < a} :=
    (measurableSet_pass hz a 0).inter (measurableSet_pass hz a i.succ)
  show Measurable fun w : Fin (m + 1) → X =>
    (if z (w 0) < a ∧ z (w i.succ) < a then g (w 0) * f (w i.succ) else 0) / votes z a w
  exact Measurable.div (Measurable.ite hp
    ((hg.comp (measurable_pi_apply 0)).mul (hf.comp (measurable_pi_apply i.succ)))
    measurable_const) (measurable_votes hz a)

theorem measurable_joint (hz : Measurable z) (hf : Measurable f) (hg : Measurable g)
    (a : ℝ) : Measurable (joint (m := m) z a f g) := by
  have hmap : Measurable (fun p : X × (Fin m → X) => ((a, p.1), p.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hav : Measurable (fun p : X × (Fin m → X) => avg z a f p.1 p.2) :=
    (measurable_avg m hz hf).comp hmap
  show Measurable fun p : X × (Fin m → X) =>
    if z p.1 < a then g p.1 * avg z a f p.1 p.2 else 0
  exact Measurable.ite (measurableSet_lt (hz.comp measurable_fst) measurable_const)
    ((hg.comp measurable_fst).mul hav) measurable_const

variable (μ : Measure X) [IsProbabilityMeasure μ]

theorem swapAt_preserving (i : Fin m) :
    MeasurePreserving (swapAt (X := X) i) (Measure.pi fun _ : Fin (m + 1) => μ)
      (Measure.pi fun _ : Fin (m + 1) => μ) :=
  measurePreserving_piCongrLeft (α := fun _ : Fin (m + 1) => X) (fun _ => μ)
    (Equiv.swap 0 i.succ)

theorem integrable_stay (hz : Measurable z) (hf : Measurable f) (hg : Measurable g)
    (hbf : ∀ x, |f x| ≤ B) (hbg : ∀ x, |g x| ≤ C) (a : ℝ) :
    Integrable (stay (m := m) z a f g) (Measure.pi fun _ : Fin (m + 1) => μ) :=
  Integrable.of_bound (measurable_stay hz hf hg a).aestronglyMeasurable (C * B)
    (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs]
      exact abs_stay_le hbf hbg w)

theorem integrable_move (hz : Measurable z) (hf : Measurable f) (hg : Measurable g)
    (hbf : ∀ x, |f x| ≤ B) (hbg : ∀ x, |g x| ≤ C) (a : ℝ) (i : Fin m) :
    Integrable (move z a i f g) (Measure.pi fun _ : Fin (m + 1) => μ) :=
  Integrable.of_bound (measurable_move hz hf hg a i).aestronglyMeasurable (C * B)
    (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs]
      exact abs_move_le hbf hbg i w)

theorem integrable_joint (hz : Measurable z) (hf : Measurable f) (hg : Measurable g)
    (hbf : ∀ x, |f x| ≤ B) (hbg : ∀ x, |g x| ≤ C) (a : ℝ) :
    Integrable (joint (m := m) z a f g) (μ.prod (Measure.pi fun _ : Fin m => μ)) :=
  Integrable.of_bound (measurable_joint hz hf hg a).aestronglyMeasurable (C * B)
    (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]
      exact abs_joint_le hbf hbg p)

/-- Exchanging the seed with candidate `i` under the iid law of all `m + 1`
coordinates exchanges the two tests in the term selecting `i`. -/
theorem integral_move_comm (z : X → ℝ) (a : ℝ) (i : Fin m) (f g : X → ℝ) :
    ∫ w, move z a i f g w ∂Measure.pi (fun _ : Fin (m + 1) => μ) =
      ∫ w, move z a i g f w ∂Measure.pi (fun _ : Fin (m + 1) => μ) :=
  ((swapAt_preserving μ i).integral_comp' (move z a i f g)).symm.trans
    (integral_congr_ae (ae_of_all _ fun w => move_swapAt z a i f g w))

variable (m)

/-- The balance form as an integral over the iid tuple of seed and pool. -/
theorem integral_cut_op (hz : Measurable z) (hf : Measurable f) (hg : Measurable g)
    (hbf : ∀ x, |f x| ≤ B) (hbg : ∀ x, |g x| ≤ C) (a : ℝ) :
    ∫ x, (if z x < a then g x * op μ m z a f x else 0) ∂μ =
      ∫ w, stay z a f g w ∂Measure.pi (fun _ : Fin (m + 1) => μ) +
        ∑ i : Fin m, ∫ w, move z a i f g w ∂Measure.pi (fun _ : Fin (m + 1) => μ) := by
  have h1 : ∫ x, (if z x < a then g x * op μ m z a f x else 0) ∂μ =
      ∫ p, joint z a f g p ∂μ.prod (Measure.pi fun _ : Fin m => μ) := by
    rw [integral_prod _ (integrable_joint (m := m) μ hz hf hg hbf hbg a)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show (if z x < a then g x * op μ m z a f x else 0) =
      ∫ y, (if z x < a then g x * avg z a f x y else 0) ∂Measure.pi fun _ : Fin m => μ
    by_cases hx : z x < a
    · simp only [ite_eq_left hx]
      exact (integral_const_mul _ _).symm
    · simp only [ite_eq_right hx, integral_zero]
  have h2 : ∫ w, joint z a f g (w 0, fun j => w j.succ)
        ∂Measure.pi (fun _ : Fin (m + 1) => μ) =
      ∫ p, joint z a f g p ∂μ.prod (Measure.pi fun _ : Fin m => μ) :=
    (integral_congr_ae (ae_of_all _ fun w =>
      congrArg (joint z a f g) (split_apply w).symm)).trans
      ((measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0).integral_comp'
        (joint z a f g))
  have h3 : ∫ w, joint z a f g (w 0, fun j => w j.succ)
        ∂Measure.pi (fun _ : Fin (m + 1) => μ) =
      ∫ w, (stay z a f g w + ∑ i : Fin m, move z a i f g w)
        ∂Measure.pi (fun _ : Fin (m + 1) => μ) :=
    integral_congr_ae (ae_of_all _ fun w => joint_eq z a f g w)
  rw [h1, ← h2, h3,
    integral_add (integrable_stay (m := m) μ hz hf hg hbf hbg a)
      (integrable_finsetSum Finset.univ fun i _ => integrable_move μ hz hf hg hbf hbg a i),
    integral_finsetSum Finset.univ fun i _ => integrable_move μ hz hf hg hbf hbg a i]

/-- Detailed balance of the pool operator on the strict cut `{z < a}` under an
arbitrary probability law for the seed and the iid candidates.  Seeds outside
the cut, including boundary seeds, do not enter either side. -/
theorem balance (hz : Measurable z) (hf : Measurable f) (hg : Measurable g)
    (hbf : ∀ x, |f x| ≤ B) (hbg : ∀ x, |g x| ≤ C) (a : ℝ) :
    ∫ x, (if z x < a then g x * op μ m z a f x else 0) ∂μ =
      ∫ x, (if z x < a then f x * op μ m z a g x else 0) ∂μ := by
  have hs : ∫ w, stay z a f g w ∂Measure.pi (fun _ : Fin (m + 1) => μ) =
      ∫ w, stay z a g f w ∂Measure.pi (fun _ : Fin (m + 1) => μ) :=
    integral_congr_ae (ae_of_all _ fun w => stay_comm z a f g w)
  have hm : ∑ i : Fin m, ∫ w, move z a i f g w ∂Measure.pi (fun _ : Fin (m + 1) => μ) =
      ∑ i : Fin m, ∫ w, move z a i g f w ∂Measure.pi (fun _ : Fin (m + 1) => μ) :=
    Finset.sum_congr rfl fun i _ => integral_move_comm μ z a i f g
  rw [integral_cut_op m μ hz hf hg hbf hbg a, integral_cut_op m μ hz hg hf hbg hbf a,
    hs, hm]

end ParticleReview.Pool
