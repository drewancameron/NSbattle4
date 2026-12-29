module

public import ParticleTimeTrapCost
public import ParticleTimeTrapFamily
public import ParticleTimeTrapKernel
public import ParticleTimeTrapBridge

/-! # A large delay at the first strict evidence hit

The initial cloud and the inward jump have a joint probability at least
exp(-50 N³). The delay on this event is at least exp(N⁴/4). The two
bounds use the same prior, proposal and tolerance for every exponent.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Set Topology NestedSampling
namespace ParticleReview.Shrinking
variable {k : ℕ} (hk : 0 < k)

private theorem trap_separation {s : ℝ} (hs : 17 ≤ s)
    (x : Point 2) (hx : x ∈ trapBox s) (y : Point 2) (hy : y ∈ trapBox (s-1)) :
    ‖y-x‖ ≤ 2 ∧ (trapFamily hk).likelihood x < (trapFamily hk).likelihood y := by
  refine ⟨(trapBox_geometry hs x hx y hy).1, (trapFamily_outer hk hs x hx).trans_lt
    (lt_of_lt_of_le (exp_lt_exp.mpr ?_) (trapFamily_inner hk hs y hy))⟩
  have h := (trapWait_inner hs).trans (div_le_self (Nat.cast_nonneg (trapWait s))
    (show 1 ≤ s by linarith))
  linarith only [h,trapWait_small hs,one_le_exp_iff.mpr (show 0 ≤ (s-3/4)^4 by positivity)]

private theorem trap_density_outer {s : ℝ} (hs : 16 ≤ s)
    (x : Point 2) (hx : x ∈ trapBox s) :
    trapNorm * exp (-1) * trapHeight s ≤ (trapFamily hk).p x ∧
    (trapFamily hk).p x ≤ trapNorm * exp 1 * trapHeight s := by
  rw [mul_assoc,mul_assoc trapNorm (exp 1)]
  exact ⟨mul_le_mul_of_nonneg_left (trapDensity_box hs hx).1 trapNorm_pos.le,
    mul_le_mul_of_nonneg_left (trapDensity_box hs hx).2 trapNorm_pos.le⟩

private theorem trap_density_inner {s : ℝ} (hs : 17 ≤ s)
    (y : Point 2) (hy : y ∈ trapBox (s-1)) :
    (trapFamily hk).p y ≤ trapNorm * exp 1 * trapHeight s := by
  have h := (trap_density_outer hk (by linarith : 16 ≤ s-1) y hy).2
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (mul_pos trapNorm_pos (exp_pos _)).le)
  exact exp_le_exp.mpr (pow_le_pow_left₀ (by linarith : 0 ≤ s-1-1/2)
    (show s-1-1/2 ≤ s-1/2 by linarith) 4)

/-- At an exact crossing the centering condition below follows from
the deterministic crossing asymptotic. Only its upper side is needed. -/
theorem trapFamily_delay {t : ℕ → ℝ}
    (ht : ∀ᶠ n in atTop, t n + 1 ≤ 3*(trapWait (population n):ℝ) + population n) :
    ∀ᶠ n in atTop, exp (-(population n)^3 * 50) ≤
      (runLaw (trapFamily hk).toSamplerData n).real {ω |
        exp ((population n)^4 / 4) ≤ firstHitTime (trapFamily hk) (trapTolerance n) n ω - t n} := by
  let M := trapFamily hk
  obtain ⟨C,c,hC,hc,hwalk⟩ := time_trap_kernel M rfl (mul_pos trapNorm_pos (exp_pos (-1)))
    (mul_pos trapNorm_pos (exp_pos 1))
  have hB : Tendsto (fun n => population n-1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-1 : ℝ) trap_population_atTop
  filter_upwards [ht,trap_population_atTop.eventually_ge_atTop 17,
    trap_population_atTop.eventually (trapFamily_mass hk),hB.eventually (trapFamily_mass hk),
    trap_cost hC hc] with n hn hs ha hb hcost
  let s := population n
  let A := trapBox s
  let B := trapBox (s-1)
  have hA := measurableSet_trapBox s
  have hB' := measurableSet_trapBox (s-1)
  obtain ⟨hstay,hjump⟩ := hwalk (trapHeight s) A B (trapHeight_pos _) hA hB'
    (trap_density_outer hk (by linarith : 16 ≤ population n))
    (trap_density_inner hk hs) (trap_separation hk hs)
  have hd : Disjoint A B :=
    disjoint_left.mpr fun x hx hy => (trap_separation hk hs x hx x hy).2.false
  have hlo (x) (hx : x ∈ A) : M.likelihood x ≤ exp (-(trapWait s:ℝ)) :=
    (trapFamily_outer hk hs x hx).trans (exp_le_exp.mpr (neg_le_neg (trapWait_small hs)))
  have hpos := div_nonneg (mul_nonneg hc.le (measureReal_nonneg (μ := M.prior) (s := B)))
    (trapHeight_pos s).le
  refine (hcost.2 _ _ ha hb).trans ((time_trap_probability M n (trapWait s)
    (trapWait_pos hs) hA hB' hd hcost.1 hpos hstay hjump hlo
    (trapFamily_inner hk hs)).trans (measureReal_mono ?_))
  intro ω hw
  change 3*(trapWait s:ℝ) + (trapWait s:ℝ) / s - (1+2*exp ((s-3/4)^4)) -
    log (2*s) ≤ firstHitTime M (trapTolerance n) n ω at hw
  change exp (s^4/4) ≤ firstHitTime M (trapTolerance n) n ω - t n
  have he := trapWait_delay (s := s) hs hn
  linarith only [hw,he]

end ParticleReview.Shrinking
