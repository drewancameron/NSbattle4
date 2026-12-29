module

public import ParticleTimeTravelEpoch

/-! # Absorbing the geometric and probabilistic constants

All exponents are chosen before taking the population limit. The
geometric factor enters through (L+2)Q, so a bound of order N there
suffices. The one-epoch probabilities do not have to be independent.
-/

@[expose] public section
noncomputable section
open Real Filter Topology NestedSampling
namespace ParticleReview.Shrinking

private theorem travel_factor_poly {A : ℝ} (h : 4 ≤ A) :
    A * (2 * (A*(1+A)+1+(1+(8*A*(1+A*(1+A))+2*A)+A)*A*A)) ≤ A^10 := by
  have ha : 0 ≤ A-4 := by linarith
  apply sub_nonneg.mp
  generalize ht : A-4 = t at ha
  rw [show A = t+4 by linarith only [ht]]
  ring_nf
  positivity

theorem timeTravelFactor_le {l : ℕ} {A R u h γ L Q r : ℝ} (hA : 4 ≤ A)
    (hr : 0 ≤ R) (hu : 0 < u) (hh : 0 ≤ h) (hγ : 0 < γ) (hz : 0 ≤ r)
    (hl : (l:ℝ) ≤ A) (hR : R ≤ A) (hu' : u⁻¹ ≤ A)
    (hh' : h ≤ A) (hγ' : γ⁻¹ ≤ A) (hz' : r ≤ A)
    (he : exp ((L+2)*Q) ≤ A) :
    timeTravelFactor l R u h (h*(1+γ⁻¹)) L Q r ≤ A^10 := by
  have h0 : 0 ≤ A := by linarith
  refine le_trans ?_ (travel_factor_poly hA)
  unfold timeTravelFactor timeTravelSlack
  rw [div_eq_mul_inv]
  gcongr

theorem time_travel_scale {C r : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ n in atTop, let N := population n
      4 ≤ exp (C*N) ∧ r ≤ exp (C*N) ∧ 3*N^2 ≤ exp (C*N) ∧
      3*exp (-(3*N^2)) ≤ exp (-N^2) := by
  have ht : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have h := tendsto_exp_atTop.comp ht
  filter_upwards [h.eventually_ge_atTop 4,h.eventually_ge_atTop r,
    (tendsto_exp_div_pow_atTop 2 |>.comp ht).eventually_ge_atTop 3,
    ht.eventually_ge_atTop 1] with n h4 hr h3 hN
  let N := population n
  have h0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have he : exp N ≤ exp (C*N) := exp_le_exp.mpr (le_mul_of_one_le_left h0.le hC)
  refine ⟨le_trans h4 he,le_trans hr he,
    le_trans ((le_div_iff₀ (by positivity : 0 < N^2)).mp h3) he,?_⟩
  have hl : 3 ≤ exp (2*N^2) :=
    (show (3:ℝ) ≤ 2*N^2+1 by nlinarith only [show 1 ≤ N from hN]).trans (add_one_le_exp _)
  exact (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans_eq
    (by rw [← exp_add]; congr 1; ring)

end ParticleReview.Shrinking
