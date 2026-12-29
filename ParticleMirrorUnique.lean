module

public import ParticleScaleBand
import all ParticleE2Comparison

/-! # Identification by the first-time equation

A candidate for the response to the terminal strict unit cut need
only be jointly Borel, bounded on the time interval and satisfy
the pointwise integral equation. The factorial bound is uniform
over all starting positions. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {s b : ℝ}

theorem clockResponse_eq (hs : 0 ≤ s) (hsb : s ≤ b) :
    refreshBackward M S.moves s b (cutTest M (r b) (fun _ => 1)) =
      scaleResponse (fun _ => S) s b :=
  backward_supported S hs hsb (scaleCut_zero M b)

theorem clockCovariance_eq (hr : S.Reversible) (hb : 0 ≤ b) :
    let f := cutTest M (r b) (fun _ => 1)
    refreshXiCov M S.moves b f b f = scaleClockVariance (fun _ => S) b := by
  intro f
  rw [scaleClock_covariance _ (scaleMeasurable_const S) (fun _ => hr) hb]
  dsimp only [refreshXiCov,f]
  rw [min_self,clockResponse_eq S le_rfl hb]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only
  rw [clockResponse_eq S hu.1.le hu.2.le]

theorem clockResponse_unique {W : ℝ → Point d → ℝ}
    (hm : Measurable (Function.uncurry W))
    (hw : ∀ u ∈ Icc 0 b, ∀ x, |W u x| ≤ exp (b-u))
    (he : ∀ u ∈ Icc 0 b, ∀ x, W u x = cutTest M (r b) (fun _ => 1) x +
      ∫ v in Ioo u b, supportedStep S v (W v) x)
    (hs : 0 ≤ s) (hsb : s ≤ b) (x : Point d) :
    scaleResponse (fun _ => S) s b x = W s x := by
  let F := fun u => scaleResponse (fun _ => S) u b
  have h (n : ℕ) : ∀ u ∈ Icc 0 b, ∀ y, |F u y - W u y| ≤ remainder b n u := by
    induction n with
    | zero =>
      intro u hu y
      have ha := abs_scaleResponse_le (fun _ => S) hu.2 y
      have hh : exp (b-u) ≤ exp b := exp_le_exp.mpr (sub_le_self _ hu.1)
      simp only [remainder,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one,two_mul]
      exact (abs_sub _ _).trans (add_le_add (ha.trans hh) ((hw u hu y).trans hh))
    | succ n ih =>
      intro u hu y
      have hi := integrableOn_scaleStep _ (scaleMeasurable_const S) u b y
      have hj : IntegrableOn (fun v => supportedStep S v (W v) y) (Ioo u b) := by
        have hv := (measurable_supportedStep_family S measurable_id hm).comp
          (measurable_id.prodMk (measurable_const (a := y)))
        refine IntegrableOn.of_bound measure_Ioo_lt_top hv.aestronglyMeasurable (exp b) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        have hh : v ∈ Icc 0 b := ⟨hu.1.trans hv.1.le,hv.2.le⟩
        exact (abs_supportedStep_le S v (hw v hh) y).trans
          (exp_le_exp.mpr (sub_le_self _ hh.1))
      have hr : IntegrableOn (remainder b n) (Ioo u b) :=
        (show Continuous (remainder b n) by unfold remainder; fun_prop).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      unfold F
      rw [scaleResponse_eq_first _ (scaleMeasurable_const S) hu.1 hu.2,
        he u hu y,add_sub_add_left_eq_sub,← integral_sub hi hj,← integral_remainder n hu.2]
      refine abs_integral_le_integral_abs.trans
        (setIntegral_mono_on (hi.sub hj).abs hr measurableSet_Ioo ?_)
      intro v hv
      have hh : v ∈ Icc 0 b := ⟨hu.1.trans hv.1.le,hv.2.le⟩
      have h₁ := (scaleResponse_bb _ (scaleMeasurable_const S) hh.2).meas
      have h₂ : Measurable (W v) := hm.comp (measurable_const.prodMk measurable_id)
      have b₁ := abs_scaleResponse_le (fun _ => S) hh.2
      have b₂ := hw v hh
      have hp := (abs_nonneg _).trans (ih v hh y)
      apply abs_le'.mpr
      exact ⟨step_sub_le S v h₁ h₂ b₁ b₂ hp (fun z => (le_abs_self _).trans (ih v hh z)) y,
        by
          rw [neg_sub]
          exact step_sub_le S v h₂ h₁ b₂ b₁ hp (fun z => (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (ih v hh z))) y⟩
  have ht : Tendsto (fun n => remainder b n s) atTop (nhds 0) := by
    simpa only [mul_zero,remainder] using
      (Real.summable_pow_div_factorial (b-s)).tendsto_atTop_zero.const_mul (2 * exp b)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (ge_of_tendsto ht (Eventually.of_forall fun n => h n s ⟨hs,hsb⟩ x)) (abs_nonneg _)))

end ParticleReview
