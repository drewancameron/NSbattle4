module

public import ParticleE2Base
public import ParticleE2Volume

/-! # E2. Paths with at least one acceptance

At the first attempt, either the remaining attempts already have an
acceptance, or all remaining attempts reject. In the latter case only a
first acceptance can contribute to the remainder. Its payoff is bounded
by the terminal test at the first proposed destination. Iterating
this split charges each path at its last acceptance. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview

variable {d : ℕ}

private theorem measurable_acceptance_at (M : Model d) (s : ℝ) (x : Point d) :
    Measurable (massAcceptance M (r s) x) :=
  Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
    (measurable_const.min (M.p_smooth.continuous.measurable.div_const _)) measurable_const

/-- The all-rejection atom and the positive remainder after any number of
attempts. Only a uniform bound on translated proposals of the test is needed. -/
theorem rareRemainder_iterate (M : Model d) (s : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ y, f y ∈ Icc 0 B)
    {C : ℝ} (hC : ∀ x : Point d, (∫ e, f (x+e) ∂M.proposal) ≤ C)
    (k : ℕ) (x : Point d) :
    ((attemptTest M (r s))^[k] f) x - (1 - rareAcceptance M s x)^k * f x ∈
      Icc 0 (k * C) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    let g := (attemptTest M (r s))^[k] f
    let u := fun y => (1 - rareAcceptance M s y)^k * f y
    let α := fun e => massAcceptance M (r s) x (x+e)
    have ha (e) : α e ∈ Icc 0 1 := massAcceptance_mem_Icc ..
    have hu (y) : u y ∈ Icc 0 (f y) := by
      obtain ⟨hl,hr⟩ := rareAcceptance_mem_Icc M s y
      exact ⟨mul_nonneg (pow_nonneg (sub_nonneg.mpr hr) _) (hb y).1,
        mul_le_of_le_one_left (hb y).1 (pow_le_one₀ (sub_nonneg.mpr hr) (sub_le_self _ hl))⟩
    have hg (y) : g y - u y ∈ Icc 0 (k*C) := ih y
    have hbf (y) : |f y| ≤ B := by rw [abs_of_nonneg (hb y).1]; exact (hb y).2
    have hmg := measurable_iterate_attemptTest M (r s) k hf
    have hbg := abs_iterate_attemptTest_le M (r s) k hbf
    have hp : Integrable (fun e => attemptPayoff M (r s) g (x,e)) M.proposal :=
      .of_bound ((measurable_attemptPayoff M (r s) hmg).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
        (ae_of_all _ fun e => abs_attemptPayoff_le M (r s) hbg (x,e))
    have hi : Integrable α M.proposal :=
      .of_bound ((measurable_acceptance_at M s x).comp
        (measurable_const_add x)).aestronglyMeasurable 1
        (ae_of_all _ fun e => by rw [Real.norm_eq_abs,abs_of_nonneg (ha e).1]; exact (ha e).2)
    have hf' : Integrable (fun e => f (x+e)) M.proposal :=
      .of_bound (hf.comp (measurable_const_add x)).aestronglyMeasurable B
        (ae_of_all _ fun e => hbf _)
    have hhold : Integrable (fun e => (1 - α e) * u x) M.proposal :=
      ((integrable_const (1:ℝ)).sub hi).mul_const (u x)
    have he : (1 - rareAcceptance M s x)^(k+1) * f x =
        ∫ e, (1 - α e) * u x ∂M.proposal := by
      rw [integral_mul_const,integral_sub (integrable_const _) hi,integral_const,
        probReal_univ,one_smul,pow_succ']
      exact mul_assoc _ _ _
    rw [Function.iterate_succ_apply',attemptTest_eq_integral,he,
      ← integral_sub hp hhold]
    constructor
    · apply integral_nonneg
      intro e
      change 0 ≤ α e * g (x+e) + (1-α e) * g x - (1-α e) * u x
      rw [add_sub_assoc, ← mul_sub]
      exact add_nonneg (mul_nonneg (ha e).1
        ((hu (x+e)).1.trans (sub_nonneg.mp (hg _).1)))
        (mul_nonneg (sub_nonneg.mpr (ha e).2) (hg x).1)
    · calc
        _ ≤ ∫ e, f (x+e) + k*C ∂M.proposal := by
          apply integral_mono (hp.sub hhold)
            (hf'.add (integrable_const _))
          intro e
          change α e * g (x+e) + (1-α e) * g x - (1-α e) * u x ≤ f (x+e) + k*C
          have h1 := mul_le_mul_of_nonneg_left (hg (x+e)).2 (ha e).1
          have h2 := mul_le_mul_of_nonneg_left (hg x).2 (sub_nonneg.mpr (ha e).2)
          have h3 := (mul_le_of_le_one_left (hu (x+e)).1 (ha e).2).trans (hu (x+e)).2
          linarith only [h1,h2,h3]
        _ ≤ _ := by
          rw [integral_add hf' (integrable_const _),integral_const,probReal_univ,one_smul]
          push_cast
          linarith only [hC x]

/-- E2. Uniform forcing from the last acceptance into the terminal set.
The constant includes the fixed attempt count. -/
theorem rareRemainder_bound (M : Model d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 1 ≤ b → ∀ s : ℝ, 0 ≤ s → s ≤ b →
      ∀ f : Point d → ℝ, Measurable f → (∀ y, f y ∈ Icc 0 (Real.exp (b-s))) →
      (∀ y, r b ≤ M.mass y → f y = 0) → ∀ x,
      replacementTest M (r s) f x - rareHolding M s x * f x ∈ Icc 0 (C * r s) := by
  obtain ⟨C,hC,h⟩ := rareProposal_bound M
  refine ⟨M.T * C, mul_nonneg (Nat.cast_nonneg _) hC, ?_⟩
  intro b hb s _ _ f hf hfb hzero x
  have hprop := h b hb _ (Real.exp_pos _).le f hf hfb hzero
  have hcancel : Real.exp (b-s) * r b = r s := by
    rw [r,r,← Real.exp_add]; congr 1; ring
  rw [hcancel] at hprop
  rw [mul_assoc]
  exact rareRemainder_iterate M s hf hfb hprop M.T x

/-- The loss of holding probability is integrably small uniformly over
the whole state space. For levels below one use the probability bound. -/
theorem rareHolding_tail (M : Model d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → ∀ x, 1 - rareHolding M s x ≤ C * r s := by
  obtain ⟨C,hC,h⟩ := rareProposal_bound M
  refine ⟨max (Real.exp 1) (M.T * C), (Real.exp_pos _).le.trans (le_max_left _ _), ?_⟩
  intro s _ x
  have hr : 0 ≤ r s := (Real.exp_pos _).le
  rcases le_total s 1 with hs|hs
  · calc
      _ ≤ 1 := sub_le_self _ (rareHolding_mem_Icc M s x).1
      _ ≤ Real.exp 1 * r s := by
        rw [r,← Real.exp_add,Real.one_le_exp_iff]; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hr
  · have hα : rareAcceptance M s x ≤ C * r s := by
      have hz (y) (hy : r s ≤ M.mass y) : massAcceptance M (r s) x y = 0 :=
        ite_eq_right (not_lt.mpr hy)
      simpa only [one_mul,rareAcceptance] using h s hs 1 zero_le_one _
        (measurable_acceptance_at M s x) (massAcceptance_mem_Icc M (r s) x) hz x
    calc
      _ ≤ M.T * rareAcceptance M s x := by
        have hle := (rareAcceptance_mem_Icc M s x).2
        have hb := one_add_mul_le_pow (show -2 ≤ -rareAcceptance M s x by linarith) M.T
        rw [← sub_eq_add_neg] at hb
        unfold rareHolding
        linarith only [hb]
      _ ≤ M.T * (C * r s) := mul_le_mul_of_nonneg_left hα (Nat.cast_nonneg _)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hr

end ParticleReview
