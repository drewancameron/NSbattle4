module

public import ParticleBandNear
public import ParticleBandInitialGap
public import ParticleBandBirthGap
public import ParticleBandPredictGap
public import ParticleBandFill

/-! # One fluctuation across nearby deterministic levels

After changing the scale to a common denominator the difference of the
sources is carried by the strip between the levels. The initial sample
and the birth innovations each have negligible variance on this scale. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking

private theorem source_gap_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (U V : Ω → ℝ) {A B P ε : ℝ} (hP : 0 < P) (he : 0 < ε)
    (hu : Integrable (fun ω => (U ω)^2) μ) (hv : Integrable (fun ω => (V ω)^2) μ)
    (ha : (∫ ω, (U ω)^2 ∂μ) ≤ A) (hb : (∫ ω, (V ω)^2 ∂μ) ≤ B) :
    μ.real {ω | ε ≤ |(U ω + V ω) / sqrt P|} ≤ (2 / ε^2) * (A/P + B/P) := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ (fun ω => add_nonneg (sq_nonneg (U ω)) (sq_nonneg (V ω))))
    (hu.add hv) (ε^2*P/2)
  simp only [integral_add hu hv] at h
  apply le_of_mul_le_mul_left _ (show 0 < ε^2*P/2 by positivity)
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)).trans
    (h.trans ((add_le_add ha hb).trans_eq ?_))
  · intro ω hω
    change ε ≤ |(U ω + V ω) / sqrt P| at hω
    rw [abs_div,abs_of_pos (sqrt_pos.mpr hP),le_div_iff₀ (sqrt_pos.mpr hP)] at hω
    have hh := pow_le_pow_left₀ (by positivity) hω 2
    rw [mul_pow,sq_sqrt hP.le,sq_abs] at hh
    change ε^2*P/2 ≤ (U ω)^2 + (V ω)^2
    nlinarith only [hh,sq_nonneg (U ω - V ω)]
  · field_simp

private theorem scale_source {a b N : ℝ} (ha : 0 < a) (hb : 0 < b) (hN : 0 < N) (u : ℝ) :
    sqrt (a/b) * (u / sqrt (N*a)) = u / sqrt (N*b) := by
  rw [sqrt_div ha.le, sqrt_mul hN.le, sqrt_mul hN.le]
  field_simp

variable {d : ℕ} (M : Model d) (x : Point d)

theorem band_source_gap_bound (J n : ℕ) {a b ε : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    (hb : b ∈ Ioc (0:ℝ) 1) (he : 0 < ε) :
    (runLaw M.toSamplerData n).real {ω | ε ≤
      |sqrt (a/b) * bandSource M x a J n ω - bandSource M x b J n ω|} ≤
      (2 / ε^2) * (|a/b-1| + (∑ i ∈ Finset.range (completed n J), ∫ ω,
        |bandPrediction M a n ω i - bandPrediction M b n ω i| ∂runLaw M.toSamplerData n) /
          (population n * b)) := by
  have hp : 0 < population n := by unfold population; positivity
  have hq := hb.1
  let U := fun ω : Noise M.toSamplerData n => -bandResponse M x 0 *
    (∑ j : Label n, ((rankMark M a (ω.1 j) - a) - (rankMark M b (ω.1 j) - b)))
  let V := fun ω : Noise M.toSamplerData n => ∑ i ∈ Finset.range (completed n J),
    -bandCoeff M x n (i+1) * ((RefreshSchedule.gaussian M).birthInnovation n i (rankMark M a) ω -
      (RefreshSchedule.gaussian M).birthInnovation n i (rankMark M b) ω)
  have hid (ω) : sqrt (a/b) * bandSource M x a J n ω - bandSource M x b J n ω =
      (U ω + V ω) / sqrt (population n * b) := by
    unfold bandSource U V
    rw [scale_source ha.1 hq hp,← sub_div,add_sub_add_comm]
    simp only [mul_sub,Finset.sum_sub_distrib]
  have hr : population n * |a-b| / (population n * b) = |a/b-1| := by
    rw [mul_div_mul_left _ _ hp.ne',
      ← show (a-b)/b = a/b-1 by field_simp,abs_div,abs_of_pos hq]
  simp_rw [hid]
  rw [← hr]
  exact source_gap_bound U V (mul_pos hp hq) he (band_initial_gap_integrable M x n a b)
    (band_birth_gap_integrable M x J n a b)
    (band_initial_gap M x n (Ioc_subset_Icc_self ha) (Ioc_subset_Icc_self hb))
    (band_birth_gap M x J n a b)

variable {x : Point d} {δ t a : ℕ → ℝ}
variable (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hx hδ hd hbig ht

theorem band_source_gap (ha : Tendsto (fun n => a n / r (t n)) atTop (𝓝 1)) :
    BandNear M (fun J n ω => sqrt (a n / r (t n)) * bandSource M x (a n) J n ω)
      (fun J n => bandSource M x (r (t n)) J n) := by
  intro ε he
  refine Eventually.of_forall fun J => ?_
  obtain ⟨ha₀,hlarge⟩ := band_level_limits M hδ hd hbig ht ha
  have h := (((ha.sub_const 1).abs).add (band_predict_gap M hx J
    (band_rank_zero M hδ hd ht) (band_rank_large M hδ hd hbig ht) ha)).const_mul (2 / ε^2)
  rw [sub_self,abs_zero,add_zero,mul_zero] at h
  filter_upwards [Peak.large_cut hlarge,ha₀.eventually_le_const zero_lt_one,
    h.eventually_le_const he] with n hp hq hn
  have hr := band_rank_mem (ht n).1
  exact (band_source_gap_bound M x J n ⟨hp.1,hq⟩ ⟨hr.1,hr.2.le⟩ he).trans hn

/-- Even a level more than a bounded number of widths away has the same
fluctuation as the centre if the two levels are asymptotically equivalent. -/
theorem band_deficit_zero (ha : Tendsto (fun n => a n / r (t n)) atTop (𝓝 1)) (ε : ℝ)
    (he : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ε ≤
      |bandDeficit M δ t n ω (a n) - bandAt M δ t n ω 0|}) atTop (𝓝 0) := by
  have hr (n : ℕ) : r (t n) / r (t n) = 1 := div_self (band_rank_mem (ht n).1).1.ne'
  have h₀ : Tendsto (fun n => r (t n) / r (t n)) atTop (𝓝 1) := by
    simp only [hr,tendsto_const_nhds]
  have hc := band_common_source M hx hδ hd hbig ht h₀
  simp only [hr,sqrt_one,one_mul] at hc
  simp only [bandAt,zero_mul,add_zero]
  exact (((band_common_source M hx hδ hd hbig ht ha).trans
    (band_source_gap M hx hδ hd hbig ht ha)).trans hc.symm).tendsto ε he

end ParticleReview.Shrinking
