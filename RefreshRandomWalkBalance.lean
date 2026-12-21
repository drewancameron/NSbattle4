module

public import RefreshRandomWalk
public import RefreshGaussianBalance
import Mathlib.MeasureTheory.Group.Prod

/-! # Prior balance for random walks with symmetric increment law

G2.43–44 use a density for the Gaussian increment. Instead, reverse the
increment under the product of spatial volume and its own law. The diagonal
rejection term cancels before this change of variables. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NestedSampling
variable {d : ℕ} (M : Model d) (Q : Measure (Point d)) [IsProbabilityMeasure Q]

/-- The endpoint exchange on position-increment pairs preserves the reference
measure even for a discrete or lower-dimensional increment distribution. -/
theorem measurePreserving_randomWalk_reversal (hs : MeasurePreserving (fun z => -z) Q Q) :
    MeasurePreserving (fun z : Point d × Point d => (z.1 + z.2, -z.2))
      (volume.prod Q) (volume.prod Q) :=
  ((MeasurePreserving.id volume).prod hs).comp (measurePreserving_add_prod volume Q)

private theorem prior_randomWalk_integral (g : Point d × Point d → ℝ) :
    ∫ z, g z ∂M.prior.prod Q = ∫ z, M.p z.1 * g z ∂volume.prod Q := by
  change ∫ z, g z ∂(volume.withDensity (fun x => ENNReal.ofReal (M.p x))).prod Q = _
  have hp := M.p_smooth.continuous.measurable.ennreal_ofReal
  have hp' : Measurable (fun z : Point d × Point d => ENNReal.ofReal (M.p z.1)) := hp.comp measurable_fst
  rw [prod_withDensity_left hp, integral_withDensity_eq_integral_toReal_smul hp'
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (M.p_pos _).le, smul_eq_mul]

private theorem integrable_randomWalk_pair {g f : Point d → ℝ}
    (hg : Measurable g) (hf : Measurable f) (hB : ∀ x, |g x| ≤ 1) (hC : ∀ x, |f x| ≤ 1) :
    Integrable (fun z => g z.1 * attemptPayoff M 1 f z) (M.prior.prod Q) := by
  have hm := (hg.comp measurable_fst).mul (measurable_attemptPayoff M 1 hf)
  apply Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
  rw [Pi.mul_apply, Function.comp_apply, Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (hB _) (abs_attemptPayoff_le M 1 hC _) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

/-- The off-diagonal flux is weighted by the smaller prior density.
No Radon–Nikodym derivative for Q is required. -/
theorem integral_mul_randomWalk_swap (hs : MeasurePreserving (fun z => -z) Q Q)
    (f g : Point d → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hB : ∀ x, |f x| ≤ 1) (hC : ∀ x, |g x| ≤ 1) :
    (∫ x, g x * (∫ z, attemptPayoff M 1 f (x,z) ∂Q) ∂M.prior) =
      ∫ x, f x * (∫ z, attemptPayoff M 1 g (x,z) ∂Q) ∂M.prior := by
  have hgf := integrable_randomWalk_pair M Q hg hf hC hB
  have hfg := integrable_randomWalk_pair M Q hf hg hB hC
  let D (z : Point d × Point d) := g z.1 * attemptPayoff M 1 f z - f z.1 * attemptPayoff M 1 g z
  let rev (z : Point d × Point d) := (z.1 + z.2, -z.2)
  have hinv : Function.Involutive rev := by intro z; simp [rev]
  have hrev := measurePreserving_randomWalk_reversal Q hs
  let T := MeasurableEquiv.ofInvolutive rev hinv hrev.measurable
  let F (z : Point d × Point d) :=
    min (M.p z.1) (M.p (z.1 + z.2)) * (g z.1 * f (z.1 + z.2) - f z.1 * g (z.1 + z.2))
  have he (z : Point d × Point d) : M.p z.1 * D z = F z := by
    have ha : M.p z.1 * massAcceptance M 1 z.1 (z.1 + z.2) =
        min (M.p z.1) (M.p (z.1 + z.2)) := by
      simpa [M.mass_lt_one] using priorDensity_mul_cut_acceptance M 1 z.1 (z.1 + z.2)
    unfold F D attemptPayoff
    rw [← ha]
    ring
  have hneg : (∫ z, F z ∂volume.prod Q) = - ∫ z, F z ∂volume.prod Q := by
    have hrev' : (F ∘ rev) = fun z => -F z := by
      funext z
      simp [F,rev,min_comm]
      ring
    calc
      _ = ∫ z, (F ∘ rev) z ∂volume.prod Q := (hrev.integral_comp T.measurableEmbedding F).symm
      _ = _ := by rw [hrev', integral_neg]
  have hd : (∫ z, D z ∂M.prior.prod Q) = 0 := by
    rw [prior_randomWalk_integral]
    simp_rw [he]
    linarith
  unfold D at hd
  rw [integral_sub hgf hfg, integral_prod _ hgf, integral_prod _ hfg, sub_eq_zero] at hd
  simpa only [integral_const_mul] using hd

/-- Prior reversibility for any reflection-invariant increment probability. -/
theorem randomWalkKernel_reversible (hs : MeasurePreserving (fun z => -z) Q Q) :
    (randomWalkKernel M Q).IsReversible M.prior := by
  apply refresh_reversible_of_swap
  intro f g hf hg hB hC
  simp_rw [integral_randomWalkKernel M Q f hf hB, integral_randomWalkKernel M Q g hg hC]
  exact integral_mul_randomWalk_swap M Q hs f g hf hg hB hC

/-- Every factor of the physical schedule satisfies detailed balance. -/
theorem RefreshSchedule.randomWalk_reversible (hs : MeasurePreserving (fun z => -z) Q Q) :
    (RefreshSchedule.randomWalk M Q).Reversible :=
  fun _ => randomWalkKernel_reversible M Q hs

end NestedSampling
