module

public import ParticleTimeTravelBudget

/-! # A pathwise stopping bound from the two prefix estimates -/

@[expose] public section
noncomputable section
open Finset NestedSampling Real
namespace ParticleReview.Shrinking
variable {d m n l : ℕ} {G D : ℕ → ℝ} {R u h J L Q : ℝ}

/-- Common factor multiplying one plus the largest initial radius. -/
def timeTravelFactor (l : ℕ) (R u h J L Q r : ℝ) : ℝ :=
  l * (2*(J+1+(1+timeTravelSlack R h J+r)*exp ((L+2)*Q)/u))

private theorem travel_factor_bound {a r : ℝ}
    (hr : 0 ≤ R) (hu : 0 < u) (hh : 0 ≤ h) (hj : 0 ≤ J)
    (ha : 0 ≤ a) (hz : 0 ≤ r)
    (ht : u*(3/4*(m:ℝ)-J) ≤ (1+timeTravelSlack R h J + (a+r))*exp ((L+2)*Q)) :
    (l:ℝ) * (m+2:ℝ) ≤ timeTravelFactor l R u h J L Q r * (1+a) := by
  have hs : 0 ≤ timeTravelSlack R h J := by unfold timeTravelSlack; positivity
  unfold timeTravelFactor
  rw [mul_assoc (l:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h1 : 1+timeTravelSlack R h J+(a+r) ≤ (1+timeTravelSlack R h J+r)*(1+a) := by
    nlinarith only [mul_nonneg hs ha,mul_nonneg hz ha]
  have h2 : 3/4*(m:ℝ)-J ≤ (1+timeTravelSlack R h J+r)*exp ((L+2)*Q)/u*(1+a) := by
    rw [div_mul_eq_mul_div _ u,le_div_iff₀' hu]
    exact ht.trans ((mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans_eq (by ring))
  linarith only [h2,show 0 ≤ (m:ℝ) from Nat.cast_nonneg _,ha,mul_nonneg hj ha]

/-- A single exceptional set for all prefixes permits selection of a prefix
from the actual hit. Reserve the last epoch for the shifted travel sum. -/
theorem time_travel_horizon (M : Model d) (ω : Noise M.toSamplerData n)
    {z : Point d} (hz : M.V z = 0) {K : ℕ} (hl₀ : 0 < l)
    (hr : 0 ≤ R) (hu : 0 < u) (hh : 0 ≤ h) (hj : 0 ≤ J)
    (hl : 8*R ≤ L*u) (hL : 1 ≤ L) (hQ : 1 ≤ Q)
    (ha : TimeSeparationAggregate d (2*L+2) Q)
    (hg : ∀ i, l*(i+1) < K → 0 ≤ G i ∧ 0 ≤ D i)
    (hs : ∀ i, l*(i+1) < K → TimeTravelStep M ω l i R u (G i) (D i))
    (hc : ∀ j, l*j < K → 3/4 * (j:ℝ) - J ≤ ∑ i ∈ range j, G i)
    (ht : ∀ j, l*j < K → (∑ i ∈ range j, D i) ≤ R*j + h) :
    (K:ℝ) ≤ timeTravelFactor l R u h J L Q ‖z‖ *
      (1 + timeEnergyMax M (fun y => ‖y‖) n ω 0) := by
  have hp : 0 ≤ timeEnergyMax M (fun y => ‖y‖) n ω 0 :=
    le_trans (norm_nonneg _) (le_timeEnergyMax M (fun y => ‖y‖) n ω 0 0)
  by_cases hk : K ≤ l
  · refine le_trans (b := (l:ℝ)*(((0:ℕ):ℝ)+2)) ?_
      (travel_factor_bound (m := 0) hr hu hh hj hp (norm_nonneg _) ?_)
    · rw [Nat.cast_zero]
      have h' : (K:ℝ) ≤ l := by exact_mod_cast hk
      linarith only [h',Nat.cast_nonneg (α := ℝ) l]
    · rw [Nat.cast_zero,mul_zero,zero_sub]
      refine le_trans (mul_nonpos_of_nonneg_of_nonpos hu.le (neg_nonpos.mpr hj)) ?_
      unfold timeTravelSlack
      positivity
  let m := (K-1)/l-1
  have hm : m+1 = (K-1)/l := Nat.sub_add_cancel
    ((Nat.le_div_iff_mul_le hl₀).mpr (by simp; omega))
  have hm' : l*(m+1) < K := by
    rw [hm]
    exact lt_of_le_of_lt (Nat.mul_div_le _ _) (by omega)
  have hbefore (i : ℕ) (hi : i ≤ m+1) : l*i < K :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hi) hm'
  have hbound : K ≤ l*(m+2) := by
    have he : (K-1)/l < m+2 := by omega
    have he' := (Nat.div_lt_iff_lt_mul hl₀).mp he
    rw [Nat.mul_comm]
    omega
  have hb := time_travel_total M ω (m := m) hz hr hu hh hj hl hL hQ ha
    (G := G) (D := D) (l := l)
    (fun i hi => (hg i (hbefore _ (by omega))).1)
    (fun i hi => (hg i (hbefore _ (by omega))).2)
    (fun i hi => hs i (hbefore _ (by omega)))
    (fun j hj' => hc j (hbefore _ (by omega))) (fun j hj' => ht j (hbefore _ hj'))
  refine le_trans ?_ (travel_factor_bound (m := m) hr hu hh hj hp (norm_nonneg _)
    ((mul_le_mul_of_nonneg_left (hc m (hbefore _ (by omega))) hu.le).trans hb))
  exact_mod_cast hbound

end ParticleReview.Shrinking
