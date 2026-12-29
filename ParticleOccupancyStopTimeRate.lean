module

public import ParticleOccupancyStopTime
public import ParticleOccupancyScale
import all ParticleOccupancyStopTimeGap

/-! # Comparing the peak deficit to the root-population scale

Below the mesh the assigned crossing rank is negligible on the scale
of the terminal cutoff. Thus a sufficiently small ratio of the root
population to the inverse peak deficit suffices for normal inference,
including in dimensions above the critical one. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

/-- Root-population scale divided by the inverse peak deficit at rank 1/(NR). -/
def occupancyTimeRatio (δ : ℕ → ℝ) (n : ℕ) :=
  sqrt (population n) / (population n * occupancyScale n (δ n))^(peakExponent M)

theorem occupancyTimeRatio_pos (δ : ℕ → ℝ) (n : ℕ) : 0 < occupancyTimeRatio M δ n :=
  div_pos (by unfold population; positivity) (Real.rpow_pos_of_pos (occupancyNorm_pos ..) _)

theorem occupancyTimeRatio_zero (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (hdim : (d:ℝ) ≤ 4 * M.b) : Tendsto (occupancyTimeRatio M δ) atTop (𝓝 0) := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : 1/2 ≤ peakExponent M := (le_div_iff₀ hd).mpr (by linarith only [hdim])
  have hu := ((tendsto_rpow_atTop (peakExponent_pos M)).comp
    (occupancyScale_tendsto hδ hρ)).const_div_atTop 1
  refine squeeze_zero (fun n => (occupancyTimeRatio_pos M δ n).le) ?_ hu
  intro n
  have hn : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hR := occupancyScale_pos n (δ n)
  unfold occupancyTimeRatio
  rw [Real.mul_rpow (zero_le_one.trans hn) hR.le,← div_div,Real.sqrt_eq_rpow]
  exact div_le_div_of_nonneg_right ((div_le_one (by unfold population; positivity)).mpr
    (Real.rpow_le_rpow_of_exponent_le hn hp)) (by positivity)

theorem submesh_crossing_mass (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    Tendsto (fun n => population n * occupancyScale n (δ n) * r (t n)) atTop (𝓝 0) := by
  have hx (n) : 0 < population n * δ n := mul_pos (by unfold population; positivity) (hδ n)
  have hρ' : Tendsto (fun n => population n * δ n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hρ,Eventually.of_forall hx⟩
  have hlog := (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp hρ'
  have hc := centre_ratio M hδ (mesh_tolerance_zero hρ) (fun n => (ht n).1)
    (fun n => (likelihood_gap_eq M _ _).mpr (ht n).2)
  have h := (hρ.sub hlog).mul hc
  rw [sub_zero,zero_mul] at h
  apply h.congr'
  filter_upwards [hρ.eventually_le_const one_pos] with n hn
  have hh := neg_nonneg.mpr (Real.log_nonpos (hx n).le hn)
  simp only [Function.comp_apply,Real.rpow_one,occupancyScale,one_div,log_inv,max_eq_right hh]
  field_simp [(hδ n).ne']
  ring

theorem submesh_time_clt_of_upper (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hupper : ∀ η : ℝ, 0 < η → ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | a / (population n * occupancyScale n (δ n)) ≤
        currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))} ≤ η)
    (hratio : Tendsto (occupancyTimeRatio M δ) atTop (𝓝 0)) :
    let D := fun n ω => t n - firstHitTime M (δ n) n ω
    let K := fun n ω => stopIndex M.toSamplerData n ω (δ n)
    TendstoInDistribution (fun n ω => sqrt (population n) * D n ω)
      atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 (lateVariance M / M.evidence ^ 2).toNNReal) ∧
    TendstoInDistribution (fun n ω => stoppedTotal M (hδ n) n ω * D n ω /
      g3EvidenceSE M n (K n ω) ω) atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  apply submesh_time_clt_of_gap M hδ hρ
  intro ε hε
  let E := fun n => {ω | ε ≤ sqrt (population n) * |t n - firstHitTime M (δ n) n ω -
    (log (normalizedRemainder M δ n ω) - log M.evidence)|}
  suffices h : Tendsto (fun n => (runLaw M.toSamplerData n).real (E n)) atTop (𝓝 0) by
    have hh := ENNReal.tendsto_ofReal h
    rw [ENNReal.ofReal_zero] at hh
    exact hh.congr fun _ => ofReal_measureReal
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun _ => hb.trans_le measureReal_nonneg,?_⟩
  intro η hη
  obtain ⟨a,ha,hu⟩ := hupper _ (half_pos hη)
  obtain ⟨c,hc,hpeak⟩ := peak_oscillation_power M (le_refl (peakExponent M))
  let U := fun n => population n * occupancyScale n (δ n)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hU : Tendsto U atTop atTop :=
    tendsto_atTop_mono (fun n => population_le_occupancyNorm n (δ n)) hN
  have hA : Tendsto (fun n => a / U n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hU.const_div_atTop a,Eventually.of_forall
      fun n => div_pos ha (occupancyNorm_pos n (δ n))⟩
  have hcost := hratio.mul_const (c * a^(peakExponent M))
  rw [zero_mul] at hcost
  filter_upwards [hu,(submesh_crossing_mass M hδ hρ ht).eventually_le_const ha,
      hA.eventually hpeak,hcost.eventually_lt_const
        (show 0 < min 1 (ε/2) * 1 / 2 by positivity)] with n hn hr hosc hsmall
  refine (measureReal_mono ?_).trans_lt (hn.trans_lt (half_lt_self hη))
  intro ω hω
  by_contra hbad
  have hp : 0 < U n := occupancyNorm_pos ..
  have hs : 1 ≤ sqrt (population n) := Real.one_le_sqrt.mpr
    (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hw : sqrt (population n) * (c * (a / U n)^(peakExponent M)) < min 1 (ε/2) * 1 / 2 := by
    rw [Real.div_rpow ha.le hp.le]
    exact lt_of_eq_of_lt (by unfold occupancyTimeRatio U; ring) hsmall
  have hl := submesh_log_row M n ω _ (ht n).1.le ((le_div_iff₀' hp).mpr hr)
    (lt_of_not_ge hbad) (by positivity) hosc hs hε hw
  have hlog : log (normalizedRemainder M δ n ω) - log M.evidence =
      t n - firstHitTime M (δ n) n ω + log (stopMean M δ n ω / fluidLiveMean M (t n) M.likelihood) :=
    log_weight_time M hδ ht n ω (stopMean_pos M δ n ω)
  unfold E at hω
  rw [Set.mem_ofPred_eq,hlog,sub_add_cancel_left,abs_neg] at hω
  exact hl.not_ge hω

end ParticleReview.Shrinking
