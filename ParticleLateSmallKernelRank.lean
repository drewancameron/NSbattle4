module

public import ParticleLateDrift
public import ParticleE2Volume

/-! # Uniform hitting bounds for a short Gaussian walk

Every partial walk started outside the inner cut must propose a point
inside it to contribute to a supported test. The bound is uniform in
the cutoff, including zero, and in the starting point. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

theorem rankMark_nonneg (a : ℝ) (x : Point d) : 0 ≤ rankMark M a x := by
  unfold rankMark cutTest
  split <;> norm_num

theorem gaussian_rank_proposal :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ a ∈ Icc (0:ℝ) 1, ∀ x,
      (∫ e, rankMark M a (x+e) ∂M.proposal) ≤ D*a := by
  obtain ⟨C,hC,h⟩ := rareProposal_bound M
  have hr : 0 < r 1 := Real.exp_pos _
  refine ⟨max C (1 / r 1),hC.trans (le_max_left ..),?_⟩
  intro a ha x
  rcases ha.1.eq_or_lt with he|hp
  · subst a
    have hn (y) : ¬ M.mass y < 0 := ENNReal.toReal_nonneg.not_gt
    simp [rankMark,cutTest,hn]
  rcases le_total a (r 1) with hs|hs
  · let b := -Real.log a
    have hb : 1 ≤ b := by
      have hh := Real.log_le_log hp hs
      rw [r,Real.log_exp] at hh
      unfold b
      linarith
    have he : r b = a := by rw [r,show -b = Real.log a by unfold b; ring,Real.exp_log hp]
    have hf (y) : rankMark M a y ∈ Icc (0:ℝ) 1 := by unfold rankMark cutTest; split <;> simp
    have hh := h b hb 1 zero_le_one _ (rankMark_measurable M a) hf (by
      rw [he]; exact fun _ hy => ite_eq_right hy.not_gt) x
    rw [he,one_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hp.le)
  · have hu : (∫ e, rankMark M a (x+e) ∂M.proposal) ≤ 1 := by
      apply (le_abs_self _).trans
      simpa using norm_integral_le_of_norm_le_const (μ := M.proposal)
        (f := fun e => rankMark M a (x+e)) (ae_of_all _ fun e => rankMark_bound M a _)
    exact hu.trans ((div_mul_cancel₀ 1 hr.ne').symm.le.trans
      (mul_le_mul (le_max_right ..) hs hr.le (by positivity)))

variable {M} {D a : ℝ} {f : Point d → ℝ}

theorem inner_walk_bound
    (hp : ∀ x, (∫ e, rankMark M a (x+e) ∂M.proposal) ≤ D*a)
    (bf : ∀ x, |f x| ≤ 1) (hs : ∀ x, a ≤ M.mass x → f x = 0)
    (k : ℕ) (q : ℝ) (x : Point d) :
    |((attemptTest M q)^[k] f) x| ≤ rankMark M a x + k * D * a := by
  induction k generalizing x with
  | zero =>
    simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,add_zero]
    rcases lt_or_ge (M.mass x) a with h|h
    · simpa only [rankMark,cutTest,ite_eq_left h] using bf x
    simp only [hs _ h,abs_zero,rankMark_nonneg]
  | succ k ih =>
    let g := (attemptTest M q)^[k] f
    have hi : Integrable (fun e => rankMark M a (x+e)) M.proposal :=
      .of_bound ((rankMark_measurable M a).comp (measurable_const_add x)).aestronglyMeasurable
        1 (ae_of_all _ fun _ => rankMark_bound ..)
    rw [Function.iterate_succ_apply',attemptTest_eq_integral]
    refine (norm_integral_le_of_norm_le (f := fun e => attemptPayoff M q g (x,e)) ((integrable_const (rankMark M a x + k*D*a)).add hi)
      (ae_of_all _ fun e => ?_)).trans ?_
    · let α := massAcceptance M q x (x+e)
      have hh : α ∈ Icc 0 1 := massAcceptance_mem_Icc ..
      change |α*g (x+e)+(1-α)*g x| ≤ rankMark M a x + k*D*a + rankMark M a (x+e)
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul,abs_of_nonneg hh.1,abs_of_nonneg (sub_nonneg.mpr hh.2)]
      refine (add_le_add (mul_le_mul_of_nonneg_left (ih (x+e)) hh.1)
        (mul_le_mul_of_nonneg_left (ih x) (sub_nonneg.mpr hh.2))).trans ?_
      linarith only [mul_nonneg hh.1 (rankMark_nonneg M a x),
        mul_nonneg (sub_nonneg.mpr hh.2) (rankMark_nonneg M a (x+e))]
    · simp only [Pi.add_apply]
      rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
      push_cast
      linarith only [hp x]

theorem gaussian_rank_kernel (M : Model d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc (0:ℝ) 1, ∀ q x,
      replacementTest M q (rankMark M a) x ≤ rankMark M a x + C * a := by
  obtain ⟨D,hD,h⟩ := gaussian_rank_proposal M
  exact ⟨M.T * D,by positivity,fun a ha q x => (le_abs_self _).trans
    (inner_walk_bound (h a ha) (rankMark_bound M a)
      (fun _ hy => ite_eq_right hy.not_gt) M.T q x)⟩

end ParticleReview.Shrinking
