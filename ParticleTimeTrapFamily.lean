module

public import ParticleTimeTrapModel
public import ParticleTimeTrapMass
public import ParticleTimeTrapPower
public import ParticleTimeTrapGeometry

/-! # Delayed improvement at reciprocal likelihood exponents

Keep the prior, proposal covariance and attempt count fixed. Pairing a
power change of the potential with the reciprocal likelihood exponent
preserves separation of the same two boxes.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real NestedSampling
namespace ParticleReview.Shrinking

/-- A two-dimensional smooth model for each likelihood exponent `1/k`. -/
def trapFamily {k : ℕ} (hk : 0 < k) : Model 2 :=
  { trapModel with
    V := trapPowerV k
    V_smooth := trapPowerV_smooth k
    V_nonneg := trapPowerV_nonneg k
    minimum_zero := ⟨0,trapPowerV_zero k⟩
    hessian := trapPowerV_hessian hk
    b := (k:ℝ)⁻¹
    b_pos := inv_pos.mpr (Nat.cast_pos.mpr hk) }

variable {k : ℕ} (hk : 0 < k) {s : ℝ}

theorem trapFamily_zero : (trapFamily hk).V 0 = 0 := trapPowerV_zero k

theorem trapFamily_prior : (trapFamily hk).prior = trapModel.prior := rfl

theorem trapFamily_mass :
    ∀ᶠ s : ℝ in atTop, exp (-10*s^2) ≤ (trapFamily hk).prior.real (trapBox s) :=
  trapBox_mass

theorem trapFamily_outer (hs : 17 ≤ s) (x : Point 2) (hx : x ∈ trapBox s) :
    (trapFamily hk).likelihood x ≤ exp (-exp (s^4)) :=
  exp_le_exp.mpr (neg_le_neg ((trapV_outer hs x hx).trans (trapPowerV_bounds hk x).1))

theorem trapFamily_inner (hs : 17 ≤ s) (y : Point 2) (hy : y ∈ trapBox (s-1)) :
    exp (-(1 + 2*exp ((s-3/4)^4))) ≤ (trapFamily hk).likelihood y :=
  exp_le_exp.mpr (neg_le_neg ((trapPowerV_bounds hk y).2.trans
    (add_le_add le_rfl (trapV_inner hs y hy))))

end ParticleReview.Shrinking
