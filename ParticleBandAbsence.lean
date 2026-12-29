module

public import ParticleBandIntegral
public import ParticleBandPresence
public import ParticleBandJoint
import CutoffDynamics

/-! # Uniform live absence above the population mesh

Integrate the historical miss approximation for the truncated target
against the Gaussian cutoff law. The error is uniform in the deterministic
Borel set, even when its entrance budget oscillates or diverges. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {x : Point d} {ε : ℝ}

/-- Live absence at the post-replacement strict hit. The integration
variable is an offset from the exact crossing rank, in band widths. -/
theorem gaussian_band_absence (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0)) (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ A : Set (Point d), MeasurableSet A →
      |bandAbsent M δ n A - ∫ D : ℝ, exp (-(fineRate M x *
        bandBudget M δ n (A ∩ {y | M.mass y < r (t n) + D * bandWidth n (t n)})))
        ∂gaussianReal 0 (rareCoefficient M x).toNNReal| < ε := by
  let := band_gaussian_atomless M x
  let K := fun n (ω : Noise M.toSamplerData n) => stopIndex M.toSamplerData n ω (δ n)
  let B := fun n (A : Set (Point d)) (z : ℝ) =>
    A ∩ {y | M.mass y < r (t n) + z * bandWidth n (t n)}
  let E := fun n (A : Set (Point d)) => {ω | ∀ i, live M.toSamplerData n ω (K n ω) i ∉ A}
  let H := fun n A z => {ω | ω ∈ occupancyMissed M (B n A z) n (K n ω)}
  let f := fun n A z => exp (-(fineRate M x * bandBudget M δ n (B n A z)))
  refine band_integral_transfer MeasurableSet E H f (bandMax_measurable M δ t)
    (gaussian_band_cdf M hx hδ hd hbig ht) ?_ ?_ ?_ ?_ he
  · filter_upwards [(occupancy_log hδ hd).eventually_ge_atTop 0] with n hn A _
    have hp : 0 ≤ population n := by unfold population; positivity
    have hc := (fineRate_pos M x).le
    constructor
    · intro a b hab
      apply exp_le_exp.mpr
      refine neg_le_neg (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hp) hn) hc)
      exact fun y hy => ⟨hy.1,lt_of_lt_of_le hy.2 (add_le_add_right
        (mul_le_mul_of_nonneg_right hab (bandWidth_pos ..).le) _)⟩
    · intro y
      exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg hc (mul_nonneg (mul_nonneg hp measureReal_nonneg) hn)))⟩
  · intro n A z ω hq hh i hi
    exact hh _ le_rfl i ⟨hi,(mass_live_le_currentMass M n ω _ i).trans_lt
      ((bandMax_lt_iff M δ t n ω z).mp hq)⟩
  · intro n A z ω hq hm
    exact band_missed_of_live M (A := B n A z) (fun _ hy => hy.2)
      (le_of_not_gt (fun h => hq.not_gt ((bandMax_lt_iff M δ t n ω z).mpr h)))
      (fun i hi => hm i hi.1)
  · intro z y θ hθ
    filter_upwards [gaussian_band_avoid_joint M hx hδ hd hbig ht y hθ,
      band_relative_level (band_offset_ratio M hδ hd hbig ht z)] with n hj hz A hA
    exact hj (B n A z) (hA.inter (measurableSet_lt M.measurable_mass measurable_const))
      (fun _ hy => lt_of_lt_of_le hy.2 hz.2)

end ParticleReview.Shrinking
