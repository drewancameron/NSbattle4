module

public import ParticleLatePositiveEnergy
public import ParticlePayoffScalar
import BorelBirthBracket

/-! # Lower bound for the variance of a signed total

The prior absolute deviation on any fixed outer band is controlled by
the initial variance and the integrated live variances up to the time
defining the band. This bound is independent of the terminal horizon
once it contains that prefix.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling NestedSampling.EvidenceBounds
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
    {f : Point d → ℝ} {t H ε : ℝ}

private theorem change_prefix (hrev : S.Reversible) (hf : BB f) (ht : 0 ≤ t)
    (htH : t ≤ H) (hε : 0 ≤ ε) :
    let U := totalCurve S H f
    2*ε * (∫ s in Ioo 0 t, ∫ x, |responseChange S s (U s) x| ∂M.prior) ≤
      t * (2*ε^2) + 2 * ∫ s in Ioo 0 H, testCov (fluidLiveMean M s) (U s) (U s) := by
  intro U
  let V s := testCov (fluidLiveMean M s) (U s) (U s)
  have hH := ht.trans htH
  obtain ⟨hm,⟨B,hB⟩,hc⟩ := totalCurve_regular S (H := H) ⟨hH,le_rfl⟩
    hf.meas hf.bound.choose_spec
  have hi : IntegrableOn V (Ioo 0 H) :=
    (borelTimeCovariance_cellLLN M hH U U hm hm hB hB hc hc).1.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hv : 0 ≤ᵐ[volume.restrict (Ioo 0 H)] V := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    let := trimmedLaw_probability M hs.1.le
    have h₂ : MemLp (U s) 2 (trimmedLaw M s) :=
      .of_bound (hm s (Ioo_subset_Icc_self hs)).aestronglyMeasurable _
        (ae_of_all _ (hB s (Ioo_subset_Icc_self hs)))
    change 0 ≤ testCov (fluidLiveMean M s) (U s) (U s)
    rw [liveVariance_eq M hs.1.le h₂]
    exact variance_nonneg _ _
  have hk : Ioo 0 t ⊆ Ioo 0 H := Ioo_subset_Ioo_right htH
  have hi' := hi.mono_set hk
  have hconst : IntegrableOn (fun _ => 2*ε^2) (Ioo 0 t) := integrableOn_const (by simp)
  have hj : IntegrableOn (fun s => 2*ε^2 + 2*V s) (Ioo 0 t) := hconst.add (hi'.const_mul _)
  rw [← integral_const_mul]
  apply le_trans _ (show (∫ s in Ioo 0 t, 2*ε^2 + 2*V s) ≤ _ from ?_)
  · refine integral_mono_of_nonneg (ae_of_all _ fun s => mul_nonneg (by positivity)
      (integral_nonneg fun _ => abs_nonneg _)) hj ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have h : s ∈ Icc 0 H := Ioo_subset_Icc_self (hk hs)
    exact responseChange_energy S hrev h.1 ⟨hm s h,B,hB s h⟩ hε
  · rw [integral_add hconst (hi'.const_mul _),setIntegral_const,Real.volume_real_Ioo_of_le ht,
      sub_zero,smul_eq_mul,integral_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hi hv hk.eventuallySubset) (by norm_num))

private theorem band_deviation (hf : BB f) (ht : 0 ≤ t) (htH : t ≤ H) (m : ℝ) :
    let U := totalCurve S H f
    (∫ x in {x | r t ≤ M.mass x}, |f x - m| ∂M.prior) ≤
      (∫ x, |U 0 x - m| ∂M.prior) +
       ∫ s in Ioo 0 t, ∫ x, |responseChange S s (U s) x| ∂M.prior := by
  intro U
  let A := {x | r t ≤ M.mass x}
  have hA : MeasurableSet A := measurableSet_le measurable_const M.measurable_mass
  have h0 : Integrable (U 0) M.prior :=
    .of_bound (measurable_totalCurve S hf.meas le_rfl (ht.trans htH)).aestronglyMeasurable _
      (ae_of_all _ (abs_totalCurve_le S hf.bound.choose_spec le_rfl (ht.trans htH)))
  have hi : Integrable (fun x => |U 0 x - m|) M.prior := (h0.sub (integrable_const _)).abs
  have hj : Integrable (Function.uncurry (fun s x => |responseChange S s (U s) x|))
      ((volume.restrict (Ioo 0 t)).prod M.prior) :=
    (responseChange_integrable S hf ht htH).abs
  have hk : Integrable (fun x => ∫ s in Ioo 0 t, |responseChange S s (U s) x|) M.prior :=
    hj.integral_prod_right
  rw [integral_integral_swap hj,← integral_add hi hk]
  apply le_trans _ (setIntegral_le_integral (s := A) (hi.add hk) (ae_of_all _ fun x =>
    add_nonneg (abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)))
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hi.add hk).integrableOn ?_
  filter_upwards [ae_restrict_mem hA] with x hx
  refine (abs_sub_le (f x) (U 0 x) m).trans (add_comm .. |>.le.trans (add_le_add le_rfl ?_))
  rw [show f x - U 0 x = _ from (responseChange_integral S hf ht htH hx).symm]
  exact abs_integral_le_integral_abs

/-- Uniform band estimate for all later deterministic horizons. -/
theorem scheduledTotalVariance_band (hrev : S.Reversible) (hf : BB f) (ht : 0 ≤ t)
    (htH : t ≤ H) (hε : 0 ≤ ε) :
    2 * ε * (∫ x in {x | r t ≤ M.mass x}, |f x - ∫ y, f y ∂M.prior| ∂M.prior) ≤
      (1 + 2*t) * ε^2 + 2 * scheduledTotalVariance S H f := by
  let g := totalCurve S H f 0
  have hH := ht.trans htH
  have hg : MemLp g 2 M.prior :=
    .of_bound (measurable_totalCurve S hf.meas le_rfl hH).aestronglyMeasurable _
      (ae_of_all _ (abs_totalCurve_le S hf.bound.choose_spec le_rfl hH))
  have hm : (∫ x, g x ∂M.prior) = ∫ x, f x ∂M.prior := by
    simpa [g,fluidLiveMean,r,cutTest,M.mass_lt_one] using
      fluidLiveMean_totalCurve S hrev le_rfl hH hf.meas hf.bound.choose_spec
  have h := twice_deviation_le M.prior hg ε
  rw [hm] at h
  have he : testCov (fun w => ∫ x, w x ∂M.prior) g g = variance g M.prior := by
    simp only [testCov,variance_eq_sub hg,pow_two,Pi.mul_apply]
  rw [scheduledTotalVariance,generalDrivingCov,min_self,he]
  apply (mul_le_mul_of_nonneg_left (band_deviation S hf ht htH (∫ x, f x ∂M.prior))
    (show 0 ≤ 2*ε by positivity)).trans
  rw [mul_add]
  refine (add_le_add h (change_prefix S hrev hf ht htH hε)).trans ?_
  linarith only [variance_nonneg g M.prior]

end ParticleReview.Shrinking
