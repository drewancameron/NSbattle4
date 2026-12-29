module

public import ParticleMeshHitLinear
import all ParticleMeshHitLinear
import all ParticleLateStopSlow

/-! # The live correction below one population mesh width

If the population times the terminal cutoff vanishes, then both the
observed and the fluid likelihood deficits vanish at the full peak
power. The same is true of the log ratio in the time identity. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

private theorem submesh_log_row (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ)
    {s A B R ε : ℝ} (hs : 0 ≤ s) (hr : r s ≤ A) (hq : currentMass M n ω k < A)
    (hB : 0 < B) (hn : ∀ x, M.mass x < A → 1-B ≤ M.likelihood x)
    (hR : 1 ≤ R) (he : 0 < ε) (hcost : R * B < min 1 (ε/2) * 1 / 2) :
    R * |log (liveMean M.toSamplerData n ω k M.likelihood / fluidLiveMean M s M.likelihood)| < ε := by
  have hlog {x : ℝ} (hx : |x - 1| ≤ B) : R * |log x| < ε/2 := by
    have hl := scaled_log zero_lt_one hR (half_pos he) ((mul_le_mul_of_nonneg_left hx
      (zero_le_one.trans hR)).trans_lt hcost)
    rwa [Real.log_one,sub_zero] at hl
  rw [← RefreshSchedule.gaussian_currentMass] at hq
  have hl := hlog (likelihood_mesh_gap M n k k ω hB hn hq hq).1
  have hf := peak_mean_bound hs hr hn
  have hm' := hlog (show |fluidLiveMean M s M.likelihood - 1| ≤ B by
    rw [abs_of_nonpos (sub_nonpos.mpr hf.2)]; linarith only [hf.1])
  have hu : 0 < liveMean M.toSamplerData n ω k M.likelihood := by
    rw [← RefreshSchedule.gaussian_liveMean]
    exact liveMean_pos ..
  have hv : 0 < fluidLiveMean M s M.likelihood :=
    div_pos (remainderCentre_pos M hs) (Real.exp_pos _)
  rw [Real.log_div hu.ne' hv.ne']
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (zero_le_one.trans hR)).trans_lt ?_
  rw [mul_add]
  exact (add_lt_add hl hm').trans_eq (add_halves ε)

private theorem submesh_log_bound {p ε : ℝ} (hp : 0 < p) (hpeak : p ≤ peakExponent M)
    (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, ∀ (ω : Noise M.toSamplerData n) (k : ℕ) {s : ℝ},
      0 ≤ s → r s ≤ a / population n → currentMass M n ω k < a / population n →
      (population n)^p *
        |log (liveMean M.toSamplerData n ω k M.likelihood / fluidLiveMean M s M.likelihood)| < ε := by
  obtain ⟨c,hc,hpeak'⟩ := peak_oscillation_power M hpeak
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hsmall := (stop_rpow_zero (hN.const_div_atTop 1) hp).const_mul c
  rw [mul_zero] at hsmall
  obtain ⟨m,hm⟩ := (hsmall.eventually_lt_const
    (show 0 < min 1 (ε/2) * 1 / 2 by positivity)).exists
  let a := 1 / population m
  have ha : 0 < a := by unfold a population; positivity
  have ht : Tendsto (fun n => a / population n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hN.const_div_atTop a,Eventually.of_forall fun n =>
      show 0 < a / population n by unfold population; positivity⟩
  refine ⟨a,ha,?_⟩
  filter_upwards [ht.eventually hpeak'] with n hn
  intro ω k s hs hr hq
  have hn' : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpos := zero_lt_one.trans_le hn'
  let R := (population n)^p
  have hR : 1 ≤ R := Real.one_le_rpow hn' hp.le
  let B := c * (a / population n)^p
  have hB : 0 < B := by unfold B; positivity
  have hscale : R * B = c * a^p := by
    unfold R B
    rw [Real.div_rpow ha.le hpos.le]
    field_simp
  exact submesh_log_row M n ω k hs hr hq hB hn hR he (hscale.trans_lt hm)

/-- The strict physical time can be replaced by a log-remainder error.
The comparison extends through the peak exponent in every dimension. -/
theorem submesh_time_gap_of_cutoff (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hcut : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ε ≤ population n * currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))}) atTop (𝓝 0))
    {p : ℝ} (hp : 0 < p) (hpeak : p ≤ peakExponent M) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ (population n)^p *
      |t n - firstHitTime M (δ n) n ω -
        (log (normalizedRemainder M δ n ω) - log M.evidence)|}) atTop (𝓝 0) := by
  obtain ⟨a,ha,h⟩ := submesh_log_bound M hp hpeak hε
  have hr := mesh_crossing_mass M hδ hρ ht
  rw [zero_mul] at hr
  have hu := ENNReal.tendsto_ofReal (hcut a ha)
  rw [ENNReal.ofReal_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [h,hr.eventually_le_const ha] with n hn hnr
  have hp' : 0 < population n := by unfold population; positivity
  rw [ofReal_measureReal]
  apply measure_mono
  intro ω hω
  by_contra hb
  have hl := hn ω _ (ht n).1.le ((le_div_iff₀' hp').mpr hnr)
    ((lt_div_iff₀' hp').mpr (lt_of_not_ge hb))
  have hlog : log (normalizedRemainder M δ n ω) - log M.evidence =
      t n - firstHitTime M (δ n) n ω + log (stopMean M δ n ω / fluidLiveMean M (t n) M.likelihood) :=
    log_weight_time M hδ ht n ω (stopMean_pos M δ n ω)
  rw [Set.mem_ofPred_eq,hlog,sub_add_cancel_left,abs_neg] at hω
  exact hl.not_ge hω

end ParticleReview.Shrinking
