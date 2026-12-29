module

public import ParticleTimeWideBlock
public import ParticleTimeWideKernel
public import ParticleTimeHoldSize
public import ParticleTimeHoldMoment
public import ParticleTimeHoldFar
public import StoppedPathDelta
import StoppingMeasurability

/-! # Integer moments of the uncapped physical time on each row

A preparatory phase raises the minimum live likelihood to a proposal
quantile of a highest label. This gives a chance of copying at every
subsequent birth. The resulting geometric bound suffices for integrability
at every fixed population and positive tolerance.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- A geometric bound for the first strict hit. The constant depends only
on the model. Only the first two populations of births and the initial
label choice incur the factor 1/N. Every tied survivor works thereafter. -/
theorem firstHitTime_geometric :
    ∃ b ∈ Ioc (0:ℝ) 1, ∀ (n : ℕ) {δ : ℝ}, 0 < δ → ∀ j : ℕ,
      let l := n+2+(n+2)+holdLength n δ+1
      (runLaw M.toSamplerData n).real {ω | j*l < stopIndex M.toSamplerData n ω δ} ≤
        (1 - (b / population n)^(n+2+(n+2)+1)*b^(holdLength n δ))^j := by
  obtain ⟨ε,b,hε,hb,hk⟩ := time_wide_kernel M
  exact ⟨b,hb,fun n _ hδ => time_wide_geometric M hε.2 hb hk hδ n _ (holdLength_spec n hδ)⟩

/-- No tail condition on the prior or likelihood is needed on a fixed row. -/
theorem firstHitTime_memLp {δ : ℝ} (hδ : 0 < δ)
    (n p : ℕ) :
    MemLp (firstHitTime M δ n) p (runLaw M.toSamplerData n) := by
  obtain ⟨b,hb,h⟩ := firstHitTime_geometric M
  let m := holdLength n δ
  have hi := time_hold_moment (runLaw M.toSamplerData n)
    (measurable_stopIndex M.toSamplerData n δ) (n+2+(n+2)+m+1)
    (time_wide_base hb n m)
    (h n hδ) p
  unfold firstHitTime
  simpa only [div_eq_mul_inv] using hi.mul_const (population n)⁻¹

theorem firstHitTime_abs_integrable {δ : ℝ}
    (hδ : 0 < δ) (n : ℕ) (a : ℝ) {q : ℝ} (hq : 0 < q) :
    Integrable (fun ω => |firstHitTime M δ n ω - a| ^ q) (runLaw M.toSamplerData n) := by
  let p := ⌈q⌉₊
  have hp : 0 < p := Nat.ceil_pos.mpr hq
  have hi : Integrable (fun ω => |firstHitTime M δ n ω - a| ^ p) (runLaw M.toSamplerData n) := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using
      ((firstHitTime_memLp M hδ n p).sub (memLp_const a)).integrable_norm_pow hp.ne'
  refine ((integrable_const (1:ℝ)).add hi).mono'
    ((continuous_abs.measurable.comp ((measurable_firstHitTime M δ n).sub_const a)).pow_const q).aestronglyMeasurable ?_
  refine ae_of_all _ fun ω => ?_
  let u := |firstHitTime M δ n ω - a|
  have hu : 0 ≤ u := abs_nonneg _
  change ‖u ^ q‖ ≤ 1 + u^p
  rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg hu _)]
  rcases le_total u 1 with h|h
  · exact (rpow_le_one hu h hq.le).trans (le_add_of_nonneg_right (pow_nonneg hu _))
  exact (rpow_le_rpow_of_exponent_le h (Nat.le_ceil q)).trans
    (by rw [rpow_natCast]; exact le_add_of_nonneg_left zero_le_one)

theorem firstHitTime_far {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n)
    (hscale : ∀ᶠ n in atTop, log ((1+δ n)/δ n) ≤ sqrt (population n) / 2)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ y : ℝ, exp (c * population n ^ 2) ≤ y →
      (runLaw M.toSamplerData n).real {ω | y ≤ (stopIndex M.toSamplerData n ω (δ n):ℝ)}
        ≤ 1/y^3 := by
  obtain ⟨b,hb,h⟩ := firstHitTime_geometric M
  exact time_hold_far (runLaw M.toSamplerData) (X := fun n ω => stopIndex M.toSamplerData n ω (δ n))
    (r := b) (m := fun n => n+2+(n+2)+holdLength n (δ n)+1) hb.1
    (fun _ => by omega) (holdLength_bound hδ hscale)
    (fun n j => (h n (hδ n) j).trans (time_wide_weaken hb n _ j)) hc

end ParticleReview.Shrinking
