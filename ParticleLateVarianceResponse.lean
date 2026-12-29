module

public import ParticleLateVarianceForcing

/-! # The smooth evidence response on an unbounded range of horizons

The growth of the positive evolution cancels against the shell weight.
Rare acceptance gives the second decaying factor required to integrate
over all future times.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {s t H C : ℝ}

private theorem integral_mass (a b : ℝ) : (∫ u in a..b, r u) = r a - r b := by
  change (∫ u in a..b, Real.exp (-u)) = _
  rw [intervalIntegral.integral_comp_neg,integral_exp]
  rfl

/-- The response to a birth at time `s` is Lipschitz in the terminal mass,
with constant proportional to the birth mass. -/
theorem evidenceResponse_tail
    (hb : ∀ u : ℝ, 0 ≤ u → ∀ x, |evidenceForcing M u x| ≤ C * r u)
    (hs : 0 ≤ s) (hst : s ≤ t) (htH : t ≤ H) (x : Point d) :
    |evidenceResponse M s H x - evidenceResponse M s t x| ≤ C * r s * (r t - r H) := by
  rw [evidenceResponse, evidenceResponse, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_evidenceForcing_response M hs (hst.trans htH) x)
      (intervalIntegrable_evidenceForcing_response M hs hst x),
    ← integral_mass, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le htH (ae_of_all _ fun u hu => ?_)
    ((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable _ _)
  have hsu := hst.trans hu.1.le
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < r u from Real.exp_pos _),
    backward_evidenceForcing_eq_positiveEvolution M hs hsu]
  apply (mul_le_mul_of_nonneg_left
    (abs_positiveEvolution_le_exp M hsu (hb u (hs.trans hsu)) x)
    (show 0 ≤ r u from (Real.exp_pos _).le)).trans_eq
  have hw : r u * Real.exp (u - s) = r s := by
    unfold r
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← hw]
  ring

theorem evidenceCorrection_bound
    (hC : 0 ≤ C) (hb : ∀ u : ℝ, 0 ≤ u → ∀ x, |evidenceForcing M u x| ≤ C * r u)
    (hs : 0 ≤ s) (hsH : s ≤ H) (x : Point d) :
    |evidenceCorrection M s H x| ≤ C * r s ^ 2 := by
  have h := evidenceResponse_tail M hb hs le_rfl hsH x
  rw [show evidenceResponse M s s x = r s * M.likelihood x by simp [evidenceResponse]] at h
  rw [evidenceCorrection, sq, ← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le)
    (mul_nonneg hC (Real.exp_pos _).le))

/-- At low-likelihood seeds the initial response stays close to the mark,
uniformly in the terminal time. -/
theorem evidenceResponse_initial_bound
    (hC : 0 ≤ C) (hb : ∀ u : ℝ, 0 ≤ u → ∀ x, |evidenceForcing M u x| ≤ C * r u)
    (ht : 0 ≤ t) (hH : 0 ≤ H) {x : Point d} (hx : r t ≤ M.mass x) :
    |evidenceResponse M 0 H x - M.likelihood x| ≤ (1 + C) * t := by
  rcases le_total H t with h|h
  · have he := abs_evidenceResponse_sub_le_sharp M le_rfl hH x
    simp only [r, neg_zero, Real.exp_zero, one_mul, sub_zero] at he
    exact he.trans (h.trans (le_mul_of_one_le_left ht (le_add_of_nonneg_right hC)))
  have hz : evidenceCorrection M t H x = 0 := by
    rw [evidenceCorrection,evidenceResponse_eq_of_mass_ge M ht h hx,sub_self]
  have h0 : evidenceCorrection M 0 H x = evidenceResponse M 0 H x - M.likelihood x := by
    simp [evidenceCorrection,r]
  rw [← h0,evidenceCorrection_eq_add_integral M le_rfl ht h x,hz,zero_add,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := 1 + C)
    (by simp [Real.volume_Ioo]) (fun u hu => ?_)).trans_eq
    (by rw [Real.volume_real_Ioo,sub_zero,max_eq_left ht])
  have hr : r u ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.1.le)
  have hc (y) : |evidenceCorrection M u H y| ≤ C :=
    (evidenceCorrection_bound M hC hb hu.1.le (hu.2.le.trans h) y).trans
      (mul_le_of_le_one_right hC (pow_le_one₀ (Real.exp_pos _).le hr))
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_positiveGenerator_le M u hc x))
  rw [abs_mul, abs_of_pos (show 0 < r u from Real.exp_pos _)]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (abs_evidenceForcing_le_one M u x)).trans hr

end ParticleReview.Shrinking
