module

public import ParticleBandResponse
public import ParticleMeshCumulants
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # One step of the band response and the limit of its damping

The response `r s * bandDamping s` solves `c' = -h c` with `h` the holding
probability at the fixed point `x`. The first theorem is the Euler step on the
population grid through `J` sweeps, uniformly over the completed indices. The
second sends the lower limit of the tail integral to infinity. Both statements
are deterministic. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real NestedSampling Set
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (x : Point d)

/-- Minus the tail integral of the loss, written as a global primitive. -/
private def bandPrim (s : ℝ) : ℝ :=
  (∫ v in (0:ℝ)..s, 1 - rareHolding M v x) - ∫ v in Ioi (0:ℝ), 1 - rareHolding M v x

private theorem bandPrim_deriv (s : ℝ) :
    HasDerivAt (bandPrim M x) (1 - rareHolding M s x) s := by
  have hf : Continuous (fun v => 1 - rareHolding M v x) :=
    continuous_const.sub (meshScale_holding_continuous M x)
  exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 s)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).sub_const _

private theorem bandPrim_eq {s : ℝ} (hs : 0 ≤ s) :
    bandPrim M x s = -∫ v in Ioi s, 1 - rareHolding M v x := by
  have hi := meshScale_loss_integrable M x
  have h := intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi hs))
  unfold bandPrim
  linarith

private theorem bandPrim_nonpos {s : ℝ} (hs : 0 ≤ s) : bandPrim M x s ≤ 0 := by
  rw [bandPrim_eq M x hs]
  exact neg_nonpos.mpr (integral_nonneg fun v => sub_nonneg.mpr (rareHolding_mem_Icc M v x).2)

private theorem bandPrim_tendsto : Tendsto (bandPrim M x) atTop (𝓝 0) := by
  have h := (intervalIntegral_tendsto_integral_Ioi 0 (meshScale_loss_integrable M x)
    tendsto_id).sub_const (∫ v in Ioi (0:ℝ), 1 - rareHolding M v x)
  rw [sub_self] at h
  exact h

/-- The response extended to the whole line by the global primitive. -/
private def bandCurve (s : ℝ) : ℝ := exp (-s + bandPrim M x s)

private theorem bandCurve_deriv (s : ℝ) :
    HasDerivAt (bandCurve M x) (-(rareHolding M s x * bandCurve M x s)) s := by
  have h1 : HasDerivAt (fun y : ℝ => -y + bandPrim M x y) (-1 + (1 - rareHolding M s x)) s :=
    (hasDerivAt_neg s).add (bandPrim_deriv M x s)
  refine h1.exp.congr_deriv ?_
  unfold bandCurve
  ring

private theorem bandCurve_eq {s : ℝ} (hs : 0 ≤ s) : bandResponse M x s = bandCurve M x s := by
  unfold bandResponse bandDamping bandCurve r
  rw [← bandPrim_eq M x hs, ← exp_add]

private theorem bandCurve_pos (s : ℝ) : 0 < bandCurve M x s := exp_pos _

private theorem bandCurve_le_one {s : ℝ} (hs : 0 ≤ s) : bandCurve M x s ≤ 1 := by
  unfold bandCurve
  rw [exp_le_one_iff]
  linarith [bandPrim_nonpos M x hs]

/-- Euler step for the response on the population grid. The error is `o(1/N)`
uniformly over the completed indices before `J` sweeps. -/
theorem band_response_step (J : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i < completed n J,
      |bandResponse M x (((i+1:ℕ):ℝ)/population n) *
          (1 + rareHolding M (i/population n) x / population n) -
        bandResponse M x (i/population n)| ≤ ε / population n := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    ((meshScale_holding_continuous M x).continuousOn (s := Icc (0:ℝ) J))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (half_pos he)
  have hm : 0 < min δ (ε/2) := lt_min hδ (half_pos he)
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / min δ (ε/2))
  filter_upwards [eventually_ge_atTop K] with n hn i hi
  have hN : 0 < population n := by unfold population; positivity
  have hNK : 1 / min δ (ε/2) < population n := by
    have h : (K:ℝ) ≤ n := by exact_mod_cast hn
    unfold population
    linarith
  have hinv : 1 / population n < min δ (ε/2) := (div_lt_comm₀ hN hm).mpr hNK
  have hinvδ : 1 / population n < δ := hinv.trans_le (min_le_left _ _)
  have hinvε : 1 / population n < ε / 2 := hinv.trans_le (min_le_right _ _)
  set a : ℝ := (i:ℝ)/population n with ha
  set b : ℝ := ((i+1:ℕ):ℝ)/population n with hb
  have hba : b - a = 1 / population n := by
    rw [ha, hb]
    push_cast
    ring
  have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hN.le
  have hab : a < b := by linarith [one_div_pos.mpr hN]
  have hbJ : b ≤ J := by
    rw [hb, div_le_iff₀ hN]
    have h1 : i + 1 ≤ completed n J := hi
    have h2 : ((completed n J : ℕ) : ℝ) ≤ population n * J :=
      Nat.floor_le (mul_nonneg hN.le (Nat.cast_nonneg _))
    calc ((i+1:ℕ):ℝ) ≤ (completed n J : ℝ) := by exact_mod_cast h1
      _ ≤ population n * J := h2
      _ = J * population n := mul_comm _ _
  obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope (bandCurve M x)
    (fun s => -(rareHolding M s x * bandCurve M x s)) hab
    (fun s _ => (bandCurve_deriv M x s).continuousAt.continuousWithinAt)
    (fun s _ => bandCurve_deriv M x s)
  obtain ⟨e, he1, he2⟩ := exists_hasDerivAt_eq_slope (bandCurve M x)
    (fun s => -(rareHolding M s x * bandCurve M x s)) hc1.2
    (fun s _ => (bandCurve_deriv M x s).continuousAt.continuousWithinAt)
    (fun s _ => bandCurve_deriv M x s)
  have hc0 : 0 ≤ c := ha0.trans hc1.1.le
  have hFbc : |bandCurve M x b - bandCurve M x c| ≤ 1 / population n := by
    have hpos : 0 < b - c := sub_pos.mpr hc1.2
    have hslope : bandCurve M x b - bandCurve M x c =
        -(rareHolding M e x * bandCurve M x e) * (b - c) := by
      rw [he2]
      field_simp
    have h1 := rareHolding_mem_Icc M e x
    have h2 := bandCurve_pos M x e
    have h3 := bandCurve_le_one M x (hc0.trans he1.1.le)
    rw [hslope, abs_mul, abs_neg, abs_mul, abs_of_pos hpos, abs_of_nonneg h1.1, abs_of_pos h2]
    calc _ ≤ 1 * (b - c) := mul_le_mul_of_nonneg_right
          ((mul_le_mul h1.2 h3 h2.le zero_le_one).trans (one_mul (1:ℝ)).le) hpos.le
      _ ≤ _ := by linarith [hc1.1]
  have hha := rareHolding_mem_Icc M a x
  have hFc0 := bandCurve_pos M x c
  have hFc1 := bandCurve_le_one M x hc0
  have hdist : |rareHolding M a x - rareHolding M c x| ≤ ε / 2 := by
    have h := hδ' a ⟨ha0, hab.le.trans hbJ⟩ c ⟨hc0, hc1.2.le.trans hbJ⟩ (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hc1.1)]
      linarith [hc1.2])
    rw [Real.dist_eq] at h
    exact h.le
  have hstep : bandCurve M x b - bandCurve M x a =
      -(rareHolding M c x * bandCurve M x c) * (1 / population n) := by
    rw [hc2, hba]
    field_simp
  have hid : bandCurve M x b * (1 + rareHolding M a x / population n) - bandCurve M x a =
      (rareHolding M a x * (bandCurve M x b - bandCurve M x c) +
        bandCurve M x c * (rareHolding M a x - rareHolding M c x)) / population n := by
    rw [show bandCurve M x a = bandCurve M x b +
      (rareHolding M c x * bandCurve M x c) * (1 / population n) by linarith]
    field_simp
    ring
  rw [bandCurve_eq M x ha0, bandCurve_eq M x (ha0.trans hab.le), hid, abs_div, abs_of_pos hN]
  refine div_le_div_of_nonneg_right ?_ hN.le
  calc _ ≤ |rareHolding M a x * (bandCurve M x b - bandCurve M x c)| +
        |bandCurve M x c * (rareHolding M a x - rareHolding M c x)| := abs_add_le _ _
    _ = rareHolding M a x * |bandCurve M x b - bandCurve M x c| +
        bandCurve M x c * |rareHolding M a x - rareHolding M c x| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hha.1, abs_of_pos hFc0]
    _ ≤ 1 * (1 / population n) + 1 * (ε / 2) :=
      add_le_add (mul_le_mul hha.2 hFbc (abs_nonneg _) zero_le_one)
        (mul_le_mul hFc1 hdist (abs_nonneg _) zero_le_one)
    _ ≤ ε := by linarith

/-- The damping factor tends to one along integer sweeps. -/
theorem band_damping_one : Tendsto (fun J : ℕ => bandDamping M x J) atTop (𝓝 1) := by
  have h := (continuous_exp.tendsto 0).comp
    ((bandPrim_tendsto M x).comp tendsto_natCast_atTop_atTop)
  rw [exp_zero] at h
  refine h.congr fun J => ?_
  simp only [Function.comp_apply]
  unfold bandDamping
  rw [← bandPrim_eq M x (Nat.cast_nonneg J)]

end ParticleReview.Shrinking
