module

public import ParticleLateStopSharp
public import ParticleLateFounderCover
import all ParticleLateStopGap
import all ParticleLateStopSlow
import ParticleLateCriticalRegion

/-! # Tightness at the endpoint power for bounded Nδ

Take an event slightly earlier than time log N. The remaining assigned
weight alone forces the strict stop to be later than that event. The
maximum rank there is of order 1/N in probability and decreases along the
row. This controls the entire physical live cloud even for tolerances
arbitrarily far below the population mesh. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

theorem gaussian_stop_cutoff_population (D : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ 2 * D ≤ A ∧ ∀ᶠ n in atTop, ∀ {ρ : ℝ}, 0 < ρ →
      population n * ρ ≤ D → (runLaw M.toSamplerData n).real {ω |
        A / population n ≤ (RefreshSchedule.gaussian M).currentMass n ω
          (stopIndex M.toSamplerData n ω ρ)} ≤ η := by
  obtain ⟨c,C,hc,hC,hq⟩ := gaussian_cutoff_upper M
  let b := max 0 D
  have hb : 0 ≤ b := le_max_left ..
  have hD : D < exp b := (le_max_right _ _).trans_lt
    ((lt_add_one b).trans_le (Real.add_one_le_exp _))
  let A := max (exp (b+1) / c) (max (2*D) (C / η))
  have hA : 0 < A := lt_of_lt_of_le (by positivity) (le_max_left ..)
  have hAc : exp (b+1) ≤ c * A := (div_le_iff₀' hc).mp (le_max_left ..)
  have hAC : C / A ≤ η := (div_le_iff₀' hA).mpr
    ((div_le_iff₀ hη).mp ((le_max_right ..).trans (le_max_right ..)))
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine ⟨A,hA,(le_max_left ..).trans (le_max_right ..),?_⟩
  filter_upwards [hN.eventually (eventually_ge_atTop A),hq,founder_window hb 0,
    (edge_log_top (-b)).eventually (eventually_ge_atTop 0)] with n hn hq' hw ht
  intro ρ hρ hd
  let k := completed n (log (population n) + -b)
  let S := RefreshSchedule.gaussian M
  have hp : 0 < population n := by unfold population; positivity
  have ha := div_pos hA hp
  have hNa : population n * (A / population n) = A := mul_div_cancel₀ A hp.ne'
  have hvol : remainingWeight n k ≤ c * (A / population n) := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_left_comm,hNa]
    exact hw.2.2.1.trans hAc
  have he := hq' k ha ((div_le_one hp).mpr hn) hw.2.1 hvol
  rw [hNa] at he
  have hρ' : ρ < r (log (population n) + -b) := by
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [edge_volume,neg_neg]
    exact hd.trans_lt hD
  refine (measureReal_mono ?_).trans (he.trans hAC)
  intro ω hω
  have hk : k < stopIndex M.toSamplerData n ω ρ := by
    simpa only [S,index,PositivePayoff.likelihood_index,RefreshSchedule.gaussian_stopIndex]
      using completed_lt_index S hρ ht hρ' n ω
  exact le_trans hω (S.antitone_currentMass n ω hk.le)

private theorem fluid_population_error (hδ : ∀ n, 0 < δ n)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (n : ℕ) (ω : Noise M.toSamplerData n) {A B : ℝ}
    (ha : r (t n) ≤ A) (hb : 0 < B)
    (hc : ∀ x, M.mass x < A → 1-B ≤ M.likelihood x)
    (hq : (RefreshSchedule.gaussian M).currentMass n ω
      (stopIndex M.toSamplerData n ω (δ n)) < A) :
    |fluidRemainder M δ t n ω - normalizedRemainder M δ n ω| ≤ B := by
  let S := RefreshSchedule.gaussian M
  let K := stopIndex M.toSamplerData n ω (δ n)
  obtain ⟨g,_,bg,_,he⟩ := peak_mark (ht n).1.le ha hb hc
  have hl := (peak_live_deviation S hb bg he hq).1
  rw [RefreshSchedule.gaussian_liveMean] at hl
  have hd := hδ n
  have hv : remainingWeight n K < δ n / (1 + δ n) := by
    simpa only [S,K,index,PositivePayoff.likelihood_index,RefreshSchedule.gaussian_stopIndex]
      using weight_lt S hd n ω
  have hv' : 0 ≤ remainingWeight n K := (exp_pos _).le
  have hw : (1+δ n)*remainingWeight n K / δ n ≤ 1 := by
    rw [div_le_one hd]
    exact ((lt_div_iff₀' (by positivity)).mp hv).le
  rw [abs_sub_comm,normalizedRemainder,fluidRemainder,liveRemainder,← sub_div,
    ← mul_sub,← mul_sub,← mul_assoc,← div_mul_eq_mul_div,abs_mul]
  refine (mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans ?_
  exact mul_le_of_le_one_left hb.le (by
    change |(1+δ n) * remainingWeight n K / δ n| ≤ _
    rwa [abs_of_nonneg (by positivity)])

/-- The bound applies also along any subsequence with Nδ bounded.
The endpoint is the smaller of 1/2 and the peak exponent 2b/d. -/
theorem shrinking_time_endpoint (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (D : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, population n * δ n ≤ D →
      (runLaw M.toSamplerData n).real {ω | B ≤
        (population n)^(min (1/2) (peakExponent M)) * |t n - firstHitTime M (δ n) n ω|} ≤ η := by
  let p := min (1/2) (peakExponent M)
  have hp : 0 < p := lt_min (by norm_num) (peakExponent_pos M)
  obtain ⟨A,hA,hD,hq⟩ := gaussian_stop_cutoff_population M D (half_pos hη)
  obtain ⟨a,ha,hosc⟩ := peak_oscillation_power M (show p ≤ peakExponent M from min_le_right ..)
  obtain ⟨C,hC,hcap⟩ := gaussian_allTotal_index M (EvidenceBounds.likelihood M).meas
    (fun x => (abs_of_pos (M.likelihood_pos x)).trans_le (M.likelihood_le_one x))
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  let L := C / (η/2)
  have hL : 0 < L := by unfold L; positivity
  let B := 2 * (a*A^p + 1 + L) / M.evidence
  have hB : 0 < B := by unfold B; positivity
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hA' : Tendsto (fun n => A / population n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hN.const_div_atTop A,Eventually.of_forall fun n =>
      show 0 < A / population n by unfold population; positivity⟩
  refine ⟨B,hB,?_⟩
  filter_upwards [hq,hA'.eventually hosc,crossing_le_twice M hδ hd ht,
    ((tendsto_rpow_atTop hp).comp hN).eventually (eventually_ge_atTop B)]
    with n hqn hpeak hcross hlarge
  intro hn
  let K := fun ω => stopIndex M.toSamplerData n ω (δ n)
  let T := fun ω => total M.toSamplerData n ω (K ω)
  let R := (population n)^p
  have hN' : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn' := zero_lt_one.trans_le hN'
  have hR : 0 < R := rpow_pos_of_pos hn' _
  have hr : R ≤ sqrt (population n) := by
    rw [sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN' (min_le_left ..)
  have hs : R / population n ≤ 1 := by
    rw [div_le_one hn']
    exact hr.trans (sqrt_le_self_iff.mpr (Or.inr hN'))
  have hl := Small.cap_exception (hcap n K) hL
  rw [show C / L = η/2 by unfold L; field_simp] at hl
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (hqn (hδ n) hn) hl).trans_eq (add_halves η)))
  intro ω hω
  by_contra hbad
  have he : R * |T ω - M.evidence| < L := by
    have h : |sqrt (population n) * (gridTotal (.gaussian M) M.likelihood n ω (K ω) -
        M.evidence)| < L := lt_of_not_ge fun h => hbad (Or.inr h)
    have hg : gridTotal (.gaussian M) M.likelihood n ω (K ω) = T ω :=
      RefreshSchedule.gaussian_total M n ω (K ω)
    rw [hg,abs_mul,abs_of_nonneg (sqrt_nonneg _)] at h
    exact (mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans_lt h
  have hcut : r (t n) ≤ A / population n := by
    refine hcross.trans ((mul_le_mul_of_nonneg_left
      (div_le_self (hδ n).le (by linarith [hδ n])) two_pos.le).trans ?_)
    rw [le_div_iff₀ hn']
    linarith only [hn,hD]
  let X := normalizedRemainder M δ n ω
  let Y := fluidRemainder M δ t n ω
  have hf : R * |Y - X| ≤ a*A^p := by
    apply (mul_le_mul_of_nonneg_left (fluid_population_error M hδ ht n ω hcut
      (by positivity) hpeak (lt_of_not_ge fun h => hbad (Or.inl h))) hR.le).trans_eq
    rw [Real.div_rpow hA.le hn'.le]
    change R * (a * (A^p / R)) = _
    field_simp
  have hx : R * |X - T ω| ≤ 1 := (mul_le_mul_of_nonneg_left
    (normalizedRemainder_gap M hδ n ω) hR.le).trans
      ((mul_one_div R _).le.trans hs)
  have hy : R * |Y - M.evidence| < a*A^p + 1 + L := by
    have h := (abs_sub_le Y X M.evidence).trans
      (add_le_add le_rfl (abs_sub_le X (T ω) M.evidence))
    linarith only [hf,hx,he,mul_le_mul_of_nonneg_left h hR.le]
  have hm : 0 < fluidLiveMean M (t n) M.likelihood :=
    div_pos (remainderCentre_pos M (ht n).1.le) (exp_pos _)
  have hlog := scaled_log hz ((one_le_div hB).mpr hlarge) zero_lt_one
    (x := Y) (by
      rw [min_self,one_mul,div_mul_eq_mul_div,div_lt_iff₀ hB]
      exact hy.trans_eq (by unfold B; field_simp))
  rw [show Y = fluidRemainder M δ t n ω from rfl,fluidRemainder,
    log_weight_time M hδ ht n ω hm,div_self hm.ne',Real.log_one,add_zero,
    div_mul_eq_mul_div,div_lt_iff₀ hB,one_mul] at hlog
  exact hlog.not_ge hω

end ParticleReview.Shrinking
