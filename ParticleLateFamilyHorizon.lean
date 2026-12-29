module

public import ParticleLateFamilyBlock
public import ParticleLateCutoffUpper

/-! # Largest live founding family on a growing Gaussian horizon

Sum increasing block probabilities by a geometric bound. After
rescaling by the population, the largest family through H is
O in probability of the square root of exp(H)/N. The event covers
each completed deletion including ties.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Shrinking
open Founder
variable {d : ℕ} {M : Model d} {n : ℕ} {B H ε : ℝ}

private theorem sum_blocks (M : Model d) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hh : ∀ l : ℕ, (l:ℝ) ≤ H → (runLaw M.toSamplerData n).real (blockEvent M ε n l) ≤
      B * Real.exp l / population n) :
    (runLaw M.toSamplerData n).real (horizonEvent M ε n H) ≤
      B * Real.exp 1 * Real.exp H / population n := by
  let μ := runLaw M.toSamplerData n
  let F := horizonEvent M ε n
  have hN : 0 < population n := by unfold population; positivity
  have hu : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h (l : ℕ) (hl : (l:ℝ) ≤ H) :
      μ.real (F ((l:ℝ)+1)) ≤ B * Real.exp ((l:ℝ)+1) / population n := by
    induction l with
    | zero =>
      rw [Nat.cast_zero,zero_add]
      apply le_trans (measureReal_mono ?_) ((hh 0 hl).trans ?_)
      · rintro ω ⟨j,hj,i,hi⟩
        exact ⟨j,Finset.mem_Icc.mpr ⟨by simp [completed],by simpa using hj⟩,i,hi⟩
      · simp only [Nat.cast_zero,Real.exp_zero]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hB) hN.le
    | succ l ih =>
      have hh' := hh (l+1) hl
      rw [Nat.cast_succ] at hl hh' ⊢
      specialize ih (by linarith)
      refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
        ((add_le_add ih hh').trans ?_))
      · rintro ω ⟨j,hj,i,hi⟩
        rcases le_total j (completed n ((l:ℝ)+1)) with h|h
        · exact Or.inl ⟨j,h,i,hi⟩
        · right
          exact ⟨j,Finset.mem_Icc.mpr (by rw [Nat.cast_succ]; exact ⟨h,hj⟩),i,hi⟩
      · rw [← add_div,Real.exp_add ((l:ℝ)+1) 1,← mul_assoc B]
        apply div_le_div_of_nonneg_right _ hN.le
        rw [← mul_two]
        exact mul_le_mul_of_nonneg_left hu (by positivity)
  have hl := Nat.floor_le hH
  apply le_trans (measureReal_mono ?_) ((h _ hl).trans ?_)
  · rintro ω ⟨j,hj,i,hi⟩
    exact ⟨j,hj.trans (Nat.floor_mono (mul_le_mul_of_nonneg_left
      (Nat.lt_floor_add_one H).le hN.le)),i,hi⟩
  · rw [mul_assoc B,← Real.exp_add]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) hB) hN.le

/-- The constants are independent of the horizon and the target
fraction. Sharpness of the square-root bound is not assumed. -/
theorem gaussian_live_family_bound (M : Model d) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop, ∀ {H ε : ℝ}, 0 ≤ H →
      H ≤ 2 * Real.log (population n) → 0 < ε →
      (runLaw M.toSamplerData n).real {ω | ∃ j ≤ completed n H, ∃ i,
        ε * population n ≤ familyLiveCount (.gaussian M) n j i ω} ≤
        A * (1 + 1/ε^2) * Real.exp H / population n := by
  obtain ⟨c,C,hc,hC,hq⟩ := gaussian_cutoff_upper M
  obtain ⟨D,hD,hi⟩ := gaussian_family_inner M
  let J := blockConstant D c
  have hJ : 0 ≤ J := blockConstant_nonneg hD hc
  let A := 1+C*c+J
  refine ⟨A * Real.exp 1,by unfold A; positivity,?_⟩
  filter_upwards [hq] with n hn
  intro H ε hH ht hε
  apply (sum_blocks M (n := n) (ε := ε)
    (show 0 ≤ C*c + J/ε^2 by positivity) hH
    (fun l hl => block_bound M hc hC hD hn (hi n) (hl.trans ht) hε)).trans
  have hA : C*c + J/ε^2 ≤ A * (1 + 1/ε^2) := by
    rw [mul_add,mul_one,← mul_div_assoc,mul_one]
    exact add_le_add (by unfold A; linarith)
      (div_le_div_of_nonneg_right (by unfold A; nlinarith) (sq_nonneg _))
  rw [mul_right_comm A (Real.exp 1)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le) (Real.exp_pos _).le) (by unfold population; positivity)

end ParticleReview.Shrinking
