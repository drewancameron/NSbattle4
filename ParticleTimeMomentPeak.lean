module

public import ParticleBandBase
public import ParticleBandHighTail
public import ParticleLateStopClock
public import ParticleLateStopDeviation
public import ParticleLateStopPeak
import ParticleFineDeficit
import CutoffDynamics

/-! # Likelihood deficits at the physical stop on and below the population mesh

A strict test at rank y/N controls the stopped maximum, including ties.
The sixth-power tail of its completed total gives a cubic tail in y.
The power bound near the peak then controls both live likelihood means.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

/-- If the maximum at the strict hit is at least y/N, the completed
total at that rank is less than the assigned mass, which is at most δ. -/
theorem time_cutoff_tail (hδ : ∀ n, 0 < δ n) (U : ℝ)
    (hU : ∀ᶠ n in atTop, population n * δ n ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ y : ℝ, 1 ≤ y →
      (runLaw M.toSamplerData n).real {ω | y ≤ population n *
        currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))} ≤ C / y ^ 3 := by
  obtain ⟨C,hC,hcut⟩ := gaussian_band_mark_tail M
  refine ⟨max ((2*U)^3) (2^6 * C), by positivity, ?_⟩
  filter_upwards [hU] with n hn
  intro y hy
  have hy' := zero_lt_one.trans_le hy
  have hp : 0 < population n := by unfold population; positivity
  by_cases hu : 2*U ≤ y
  · let a := y / population n
    have ha : 0 < a := div_pos hy' hp
    by_cases h1 : a ≤ 1
    · have hmesh : 1 / population n ≤ a := div_le_div_of_nonneg_right hy hp.le
      have hs := hcut n a (sqrt y / 2) hmesh h1 (by positivity)
        (rankMark_measurable M a) (rankMark_bound M a)
        (fun _ h => ite_eq_right h.not_gt)
      rw [integral_rankMark M ⟨ha.le,h1⟩,div_pow,div_div_eq_mul_div,
        show sqrt y ^ 6 = y^3 by rw [show 6 = 2*3 by decide,pow_mul,sq_sqrt hy'.le],
        mul_comm C] at hs
      refine (measureReal_mono ?_).trans (hs.trans
        (div_le_div_of_nonneg_right (le_max_right ..) (by positivity)))
      intro ω hω
      let k := stopIndex M.toSamplerData n ω (δ n)
      have hq : a ≤ (RefreshSchedule.gaussian M).currentMass n ω k := by
        rw [RefreshSchedule.gaussian_currentMass]
        exact (div_le_iff₀' hp).mpr hω
      have ht := lt_of_not_ge (mt (rankTotal_bridge (.gaussian M) a n ω k).1.mpr hq.not_gt)
      have hv : remainingWeight n k ≤ δ n / (1 + δ n) := by
        simpa only [k,index,PositivePayoff.likelihood_index,RefreshSchedule.gaussian_stopIndex]
          using (weight_lt (.gaussian M) (hδ n) n ω).le
      have hl : δ n / (1 + δ n) ≤ δ n :=
        div_le_self (hδ n).le (le_add_of_nonneg_right (hδ n).le)
      have hb : 2 * δ n ≤ a := (le_div_iff₀' hp).mpr (by linarith only [hu,hn])
      have he : sqrt y / 2 * sqrt a = sqrt (population n) * (a / 2) := by
        rw [show y = population n * a from (mul_div_cancel₀ _ hp.ne').symm,
          sqrt_mul hp.le,div_mul_eq_mul_div,mul_assoc,mul_self_sqrt ha.le,mul_div_assoc]
      refine ⟨k,?_⟩
      rw [he]
      exact mul_le_mul_of_nonneg_left ((show a/2 ≤
        -(gridTotal (.gaussian M) (rankMark M a) n ω k - a) by
          linarith only [ht,hv,hl,hb]).trans (neg_le_abs _)) (sqrt_nonneg _)
    · refine (measureReal_mono (s₂ := ∅) ?_).trans ?_
      · intro ω hω
        have hq : a ≤ (RefreshSchedule.gaussian M).currentMass n ω
            (stopIndex M.toSamplerData n ω (δ n)) := by
          rw [RefreshSchedule.gaussian_currentMass]
          exact (div_le_iff₀' hp).mpr hω
        rw [← RefreshSchedule.mass_deleted_succ] at hq
        exact (h1 (hq.trans (M.mass_lt_one _).le)).elim
      · rw [measureReal_empty]
        positivity
  · exact measureReal_le_one.trans ((one_le_div (by positivity)).mpr
      ((pow_le_pow_left₀ hy'.le (lt_of_not_ge hu).le 3).trans (le_max_left ..)))

/-- Extend the peak bound to all positive cuts by increasing the constant. -/
private theorem peak_all_cuts {p : ℝ} (hp : 0 < p) (hpeak : p ≤ peakExponent M) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 < A → ∀ x, M.mass x < A → 1 - c*A^p ≤ M.likelihood x := by
  obtain ⟨c,hc,h⟩ := peak_oscillation_power M hpeak
  obtain ⟨a,ha,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  refine ⟨max c (1/a^p),by positivity,?_⟩
  intro A hA x hx
  rcases lt_or_ge A a with hlt | hge
  · have hsmall' : ∀ z, M.mass z < A → 1 - c*A^p ≤ M.likelihood z :=
      hsmall (show A ∈ Ioo (0:ℝ) a from ⟨hA,hlt⟩)
    exact le_trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) _) (hsmall' x hx)
  · have hlarge : 1 ≤ max c (1/a^p) * A^p :=
      (div_le_iff₀ (by positivity : 0 < A^p)).mp
        ((div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos ha p)
          (Real.rpow_le_rpow ha.le hge hp.le)).trans (le_max_right ..))
    exact (sub_nonpos.mpr hlarge).trans (M.likelihood_pos x).le

/-- Any positive deterministic rank scale transfers from the physical
maximum to the corresponding power of the likelihood deficit. -/
theorem time_stopMean_tail_of_cutoff {L : ℕ → ℝ} (hL : ∀ n, 0 < L n)
    (hcut : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ y : ℝ, 1 ≤ y →
      (runLaw M.toSamplerData n).real {ω | y ≤ L n *
        currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))} ≤ C / y ^ 3)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hpeak : p ≤ peakExponent M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ y : ℝ, 1 ≤ y →
      (runLaw M.toSamplerData n).real {ω | y ≤ (L n)^p * |stopMean M δ n ω - 1|} ≤ C / y ^ 3 := by
  obtain ⟨C,hC,hq⟩ := hcut
  obtain ⟨c,hc,hcut⟩ := peak_all_cuts M hp hpeak
  refine ⟨max ((2*c)^3) ((2*c)^3 * C),by positivity,?_⟩
  filter_upwards [hq] with n hn
  intro y hy
  have hy' := zero_lt_one.trans_le hy
  by_cases hlarge : 2*c ≤ y
  · let z := y/(2*c)
    have hz : 1 ≤ z := (one_le_div (by positivity)).mpr hlarge
    have hz' := zero_lt_one.trans_le hz
    have h := hn z hz
    rw [show C / z^3 = (2*c)^3 * C / y^3 by unfold z; rw [div_pow,div_div_eq_mul_div,mul_comm C]]
      at h
    refine (measureReal_mono ?_).trans (h.trans
      (div_le_div_of_nonneg_right (le_max_right ..) (by positivity)))
    intro ω hω
    by_contra he
    have hLn := hL n
    let k := stopIndex M.toSamplerData n ω (δ n)
    have hm : currentMass M n ω k < z / L n := (lt_div_iff₀' hLn).mpr (lt_of_not_ge he)
    have hl : 1 - c * (z / L n)^p ≤ stopMean M δ n ω :=
      le_liveMean _ n k ω M.likelihood fun i => hcut _ (by positivity) _
        ((mass_live_le_currentMass M n ω k i).trans_lt hm)
    have hu : stopMean M δ n ω ≤ 1 := by
      unfold stopMean
      rw [← RefreshSchedule.gaussian_liveMean]
      exact liveMean_le_one ..
    have ha : |stopMean M δ n ω - 1| ≤ c * (z / L n)^p := by
      rw [abs_of_nonpos (sub_nonpos.mpr hu)]
      linarith only [hl]
    apply (half_lt_self hy').not_ge
    calc
      y ≤ (L n)^p * |stopMean M δ n ω - 1| := hω
      _ ≤ (L n)^p * (c * (z / L n)^p) :=
        mul_le_mul_of_nonneg_left ha (Real.rpow_pos_of_pos hLn p).le
      _ = c * z^p := by rw [Real.div_rpow hz'.le hLn.le]; field_simp
      _ ≤ c * z := mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hz hp1) hc.le
      _ = y / 2 := by unfold z; field_simp
  · exact measureReal_le_one.trans ((one_le_div (by positivity)).mpr
      ((pow_le_pow_left₀ hy'.le (lt_of_not_ge hlarge).le 3).trans (le_max_left ..)))

/-- The post-replacement live mean counts all tied survivors. -/
theorem time_stopMean_tail (hδ : ∀ n, 0 < δ n) (U : ℝ)
    (hU : ∀ᶠ n in atTop, population n * δ n ≤ U)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hpeak : p ≤ peakExponent M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ y : ℝ, 1 ≤ y →
      (runLaw M.toSamplerData n).real {ω | y ≤ (population n)^p *
        |stopMean M δ n ω - 1|} ≤ C / y ^ 3 :=
  time_stopMean_tail_of_cutoff M (L := population) (fun _ => by unfold population; positivity)
    (time_cutoff_tail M hδ U hU) hp hp1 hpeak

/-- The deterministic crossing has a bounded scaled likelihood deficit. -/
theorem time_fluidMean_bound (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) (U : ℝ)
    (hU : ∀ᶠ n in atTop, population n * δ n ≤ U)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {p : ℝ} (hp : 0 < p) (hpeak : p ≤ peakExponent M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (population n)^p *
      |fluidLiveMean M (t n) M.likelihood - 1| ≤ C := by
  obtain ⟨c,hc,hcut⟩ := peak_all_cuts M hp hpeak
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  obtain ⟨m,hm⟩ := hU.exists
  have hU' : 0 < U := (mul_pos (by unfold population; positivity) (hδ m)).trans_le hm
  have hr := band_rank_ratio M hδ hd ht
  refine ⟨c * ((M.evidence+1)*U)^p,by positivity,?_⟩
  filter_upwards [hU,hr.eventually_le_const (lt_add_one M.evidence)] with n hn hrn
  have hN : 0 < population n := by unfold population; positivity
  have hpos : 0 < r (t n) := Real.exp_pos _
  have ha : population n * r (t n) ≤ (M.evidence+1)*U := by
    refine (mul_le_mul_of_nonneg_left ((div_le_iff₀ (hδ n)).mp hrn) hN.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  obtain ⟨hl,hu⟩ := peak_mean_bound (ht n).1.le le_rfl (hcut (r (t n)) hpos)
  have hb : |fluidLiveMean M (t n) M.likelihood - 1| ≤ c * (r (t n))^p := by
    rw [abs_of_nonpos (sub_nonpos.mpr hu)]
    linarith only [hl]
  refine (mul_le_mul_of_nonneg_left hb (Real.rpow_pos_of_pos hN p).le).trans ?_
  rw [mul_left_comm,← Real.mul_rpow hN.le hpos.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_pos hN hpos).le ha hp.le) hc.le

end ParticleReview.Shrinking
