module

public import EvidenceProjection
public import CenteredClassDrift
public import PopulationBalance
public import LiveCompanion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The completed evidence projection on the original sampler (G5.53–55) -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ}

/-- The second summation-by-parts identity of G5.53, including k=0.
The post-deletion weight w_j/N in the G5 sum is essential to this exact formula. -/
theorem g5Total_eq_weighted_record (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    g5DeadSum M.toSamplerData n ω k + liveRemainder M.toSamplerData n ω k =
      remainingWeight n k * recordMean M n ω k M.likelihood +
        ∑ j ∈ Finset.range k, eventWeight n (j+1) *
          (recordMean M n ω j M.likelihood - liveMean M.toSamplerData n ω j M.likelihood) := by
  have hN : 0 < population n := by unfold population; positivity
  have hL : M.toSamplerData.likelihood = M.likelihood := rfl
  induction k with
  | zero => simp [g5DeadSum,liveRemainder,recordMean,liveMean,live,hL]
  | succ k ih =>
    have h := population_mul_liveMean_succ_sub M.toSamplerData n ω k M.likelihood
    have hstep :
        liveMean M.toSamplerData n ω (k+1) M.likelihood - liveMean M.toSamplerData n ω k M.likelihood =
          (M.likelihood (birth M.toSamplerData n ω (k+1)) -
            M.likelihood (deleted M.toSamplerData n ω (k+1))) / population n := by
      rw [eq_div_iff hN.ne',mul_comm]; exact h
    simp only [g5DeadSum, liveRemainder, hL, Finset.sum_range_succ,recordMean_succ,
      eventWeight, Nat.add_sub_cancel] at ih ⊢
    change _ + (remainingWeight n (k+1) / population n) * M.likelihood _ +
      remainingWeight n (k+1) * liveMean M.toSamplerData n ω (k+1) M.likelihood = _
    linear_combination ih + remainingWeight n (k+1) * hstep

/-- The first G5.53 identity retains the initial live mean and uses the
newborn at j+1 with the live mean immediately before that replacement. -/
theorem g5Total_eq_initial_add_birth_sum (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) :
    g5DeadSum M.toSamplerData n ω k + liveRemainder M.toSamplerData n ω k =
      liveMean M.toSamplerData n ω 0 M.likelihood +
        ∑ j ∈ Finset.range k, remainingWeight n (j+1) / population n *
          (M.likelihood (birth M.toSamplerData n ω (j+1)) -
            widthFactor n * liveMean M.toSamplerData n ω j M.likelihood) := by
  rw [g5Total_eq_weighted_record]
  induction k with
  | zero => simp [remainingWeight,recordMean,liveMean,live]
  | succ k ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,recordMean_succ]
    have hw : remainingWeight n k - remainingWeight n (k+1) =
        widthFactor n * (remainingWeight n (k+1) / population n) :=
      eventWeight_eq_g5 n (k+1) (by omega)
    simp only [eventWeight,Nat.add_sub_cancel] at ih ⊢
    linear_combination ih - liveMean M.toSamplerData n ω k M.likelihood * hw

private theorem continuous_weight : Continuous r := continuous_exp.comp continuous_neg

private theorem integral_weight (a b : ℝ) : (∫ s in a..b, r s) = r a - r b := by
  change (∫ s in a..b, exp (-s)) = _
  rw [intervalIntegral.integral_comp_neg,integral_exp]
  rfl

/-- Weighted integration of completed values through the original time, keeping
the possibly partial last cell. Each full coefficient is the exact shell width. -/
theorem weighted_integral_completed_step (n : ℕ) (p : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => r s * p (completed n s)) volume 0 t ∧
    (∫ s in 0..t, r s * p (completed n s)) =
      (∑ j ∈ Finset.range (completed n t), eventWeight n (j+1) * p j) +
        (remainingWeight n (completed n t) - r t) * p (completed n t) := by
  let N := population n
  let a (k : ℕ) := (k:ℝ)/N
  let F (s : ℝ) := r s * p (completed n s)
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hw (j) : r (a j) = remainingWeight n j := by simp [a,N,r,remainingWeight,population,neg_div]
  have hmono (j : ℕ) : a j ≤ a (j+1) := by dsimp [a]; gcongr; omega
  have hcell (j : ℕ) {b : ℝ} (hl : a j ≤ b) (hr : b ≤ a (j+1)) :
      IntervalIntegrable F volume (a j) b ∧ (∫ s in a j..b, F s) = (r (a j)-r b)*p j := by
    have he : (Ioo (a j) b).EqOn F (fun s => r s * p j) := by
      intro s hs
      have h₁ := (div_lt_iff₀ hN).mp hs.1
      have h₂ := (lt_div_iff₀ hN).mp (hs.2.trans_le hr)
      rw [mul_comm s N] at h₁ h₂
      have hj : completed n s = j :=
        (Nat.floor_eq_iff ((Nat.cast_nonneg j).trans h₁.le)).mpr ⟨h₁.le,by simpa using h₂⟩
      simp [F,hj]
    constructor
    · apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hl).mpr
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hl).mp
        ((continuous_weight.mul_const (p j)).intervalIntegrable _ _)).congr_fun he.symm measurableSet_Ioo
    · rw [intervalIntegral.integral_congr_Ioo_of_le hl he,intervalIntegral.integral_mul_const,integral_weight]
  let k := completed n t
  have hl : a k ≤ t := (div_le_iff₀ hN).mpr (by simpa [k,completed,N,mul_comm] using Nat.floor_le (mul_nonneg hN.le ht))
  have hr : t ≤ a (k+1) := (le_div_iff₀ hN).mpr (by simpa [k,completed,N,mul_comm] using (Nat.lt_floor_add_one (N*t)).le)
  have hfull (j : ℕ) := hcell j (hmono j) le_rfl
  have hi := IntervalIntegrable.trans_iterate (n := k) (fun j _ => (hfull j).1)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := k) (fun j _ => (hfull j).1)
  change IntervalIntegrable F volume 0 t ∧ _
  rw [show (0:ℝ) = a 0 by simp [a]]
  refine ⟨hi.trans (hcell k hl hr).1,?_⟩
  change (∫ s in a 0..t, F s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi (hcell k hl hr).1,← hsum,(hcell k hl hr).2]
  simp only [(hfull _).2,hw,eventWeight,Nat.add_sub_cancel,k]

/-- G5.53 at every physical time in completed-record coordinates. The last
term restores the post-replacement live weight at the actual last grid point. -/
theorem g5Total_eq_completed_projection (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) :
    let k := completed n t
    g5DeadSum M.toSamplerData n ω k + liveRemainder M.toSamplerData n ω k =
      r t * recordMean M n ω k M.likelihood +
      (∫ s in 0..t, r s * (recordMean M n ω (completed n s) M.likelihood -
        liveMean M.toSamplerData n ω (completed n s) M.likelihood)) +
      (remainingWeight n k - r t) * liveMean M.toSamplerData n ω k M.likelihood := by
  dsimp only
  rw [g5Total_eq_weighted_record, (weighted_integral_completed_step n (fun j =>
    recordMean M n ω j M.likelihood - liveMean M.toSamplerData n ω j M.likelihood) ht).2]
  ring

private theorem likelihood_fluid_projection (M : Model d) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => r s * (fluidRecordMean M s M.likelihood - fluidLiveMean M s M.likelihood)) volume 0 t ∧
    M.evidence = r t * fluidRecordMean M t M.likelihood +
      ∫ s in 0..t, r s * (fluidRecordMean M s M.likelihood - fluidLiveMean M s M.likelihood) := by
  let μ := fun s => fluidLiveMean M s M.likelihood
  let ν := fun s => M.evidence + ∫ v in 0..s, μ v
  have hm : Continuous μ := (continuous_remainderCentre M).div continuous_weight (fun s => (exp_pos _).ne')
  have hν (s) : HasDerivAt ν (μ s) s := by
    simpa only [zero_add] using (intervalIntegral.integral_hasDerivAt_right (hm.intervalIntegrable 0 s)
      hm.aestronglyMeasurable.stronglyMeasurableAtFilter hm.continuousAt).const_add M.evidence
  have hr (s) : HasDerivAt r (-r s) s := by
    change HasDerivAt (fun u : ℝ => exp (-u)) (-exp (-s)) s
    simpa using ((hasDerivAt_id s).neg.exp)
  have hνeq (s) (hs : 0 ≤ s) : fluidRecordMean M s M.likelihood = ν s := by
    have hb (x) : |M.likelihood x| ≤ 1 := (abs_of_pos (M.likelihood_pos x)).le.trans (M.likelihood_le_one x)
    have hmeas : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
    rw [fluidRecordMean_eq_prior_add_inflow M hs hmeas hb]
    simp only [fluidLiveMean_replacementTest M _ hmeas hb]
    rfl
  have he (s) : HasDerivAt (fun v => -(r v * ν v)) (r s * (ν s - μ s)) s := by
    convert ((hr s).mul (hν s)).neg using 1
    ring
  have hi := (continuous_weight.mul ((continuous_iff_continuousAt.mpr (fun s => (hν s).continuousAt)).sub hm)).intervalIntegrable (μ := volume) 0 t
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun x _ => he x) hi
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mpr
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp hi).congr_fun
      (fun s hs => by rw [hνeq _ hs.1.le]; rfl) measurableSet_Ioo
  rw [hνeq _ ht,intervalIntegral.integral_congr_Ioo_of_le ht
    (g := fun s => r s * (ν s - μ s)) (fun s hs => by rw [hνeq s hs.1.le]),hI]
  simp [ν,r]


/-- The completed evidence in G5.55 is projected from the interpolated
historical record evaluated on L and the actual post-replacement live mean. -/
def evidenceLiveProjection (M : Model d) (F : Tests M m l) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  r t * centeredRecord M n ω t M.likelihood +
    ∫ s in 0..t, r s * (centeredRecord M n ω s M.likelihood - fluctuation M F n ω s (.live F.likelihoodIndex))

private def fractionalLikelihood (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (s : ℝ) : ℝ :=
  (population n*s - completed n s) * M.likelihood (birth M.toSamplerData n ω (completed n s+1))/population n

private theorem recordAt_likelihood_eq (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (s : ℝ) :
    recordAt M n ω s M.likelihood = recordMean M n ω (completed n s) M.likelihood + fractionalLikelihood M n ω s := by
  simp only [recordAt,fractionalLikelihood]
  split_ifs with h
  · simp [h]
  · rfl

private theorem fractionalLikelihood_bounds (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {s : ℝ} (hs : 0 ≤ s) : fractionalLikelihood M n ω s ∈ Icc 0 (1/population n) := by
  have hN : 0 < population n := by unfold population; positivity
  have hθ : 0 ≤ population n*s - completed n s := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le hs))
  have hθ' : population n*s - completed n s ≤ 1 := by unfold completed; linarith only [Nat.lt_floor_add_one (population n*s)]
  exact ⟨div_nonneg (mul_nonneg hθ (M.likelihood_pos _).le) hN.le,
    div_le_div_of_nonneg_right ((mul_le_of_le_one_right hθ (M.likelihood_le_one _)).trans hθ') hN.le⟩

private theorem weighted_fractionalLikelihood (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) :
    let Δ := fractionalLikelihood M n ω
    IntervalIntegrable (fun s => r s * Δ s) volume 0 t ∧
    r t * Δ t + (∫ s in 0..t, r s * Δ s) ∈ Icc 0 (1/population n) := by
  intro Δ
  have hN : 0 < population n := by unfold population; positivity
  have hmj : Measurable (completed n) := (measurable_const.mul measurable_id).nat_floor
  have hm : Measurable Δ := (((measurable_const.mul measurable_id).sub ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hmj)).mul
    ((measurable_of_countable (fun j => M.likelihood (birth M.toSamplerData n ω (j+1)))).comp hmj)).div_const _
  have hΔ (s) (hs : 0 ≤ s) := fractionalLikelihood_bounds M n ω hs
  have hbound (s) (hs : 0 ≤ s) : 0 ≤ r s * Δ s ∧ r s * Δ s ≤ r s * (1 / population n) :=
    ⟨mul_nonneg (exp_pos _).le (hΔ s hs).1, mul_le_mul_of_nonneg_left (hΔ s hs).2 (exp_pos _).le⟩
  have hi : IntervalIntegrable (fun s => r s * Δ s) volume 0 t := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    have : IsFiniteMeasure (volume.restrict (Ioc 0 t)) := isFiniteMeasure_restrict.mpr (by simp)
    apply Integrable.of_bound (continuous_weight.measurable.mul hm).aestronglyMeasurable (1/population n)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 t) measurableSet_Ioc] with s hs
    change ‖r s * Δ s‖ ≤ _
    rw [Real.norm_of_nonneg (hbound s hs.1.le).1]
    exact (hbound s hs.1.le).2.trans (mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le)))
  refine ⟨hi,add_nonneg (hbound t ht).1 (intervalIntegral.integral_nonneg ht fun s hs => (hbound s hs.1).1),?_⟩
  have hu := intervalIntegral.integral_mono_on ht hi ((continuous_weight.mul_const (1/population n)).intervalIntegrable _ _)
    (fun s hs => (hbound s hs.1).2)
  rw [intervalIntegral.integral_mul_const,integral_weight,show r 0 = 1 by simp [r]] at hu
  linarith only [(hbound t ht).2,hu]

/-- G5.55 on each physical run for the challenge quadrature. Positivity of L
lets the endpoint and integrated interpolation errors share one 1/N budget.
The exact-width conversion and final live weight cost at most 2/N together. -/
theorem abs_completedEvidence_sub_liveProjection (M : Model d) (F : Tests M m l) (n : ℕ)
    (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    |fluctuation M F n ω t .evidence - evidenceLiveProjection M F n ω t| ≤ 2/sqrt (population n) := by
  let N := population n
  let k := completed n t
  let w := remainingWeight n k
  let D := M.toSamplerData
  let R (s : ℝ) := recordMean M n ω (completed n s) M.likelihood
  let L (s : ℝ) := liveMean D n ω (completed n s) M.likelihood
  let Δ := fractionalLikelihood M n ω
  let A (s : ℝ) := r s * (R s - L s)
  let B (s : ℝ) := r s * Δ s
  let C (s : ℝ) := r s * (fluidRecordMean M s M.likelihood - fluidLiveMean M s M.likelihood)
  have hN : 0 < N := by dsimp [N,population]; positivity
  have ha : IntervalIntegrable A volume 0 t := (weighted_integral_completed_step n (fun j =>
    recordMean M n ω j M.likelihood - liveMean D n ω j M.likelihood) ht).1
  obtain ⟨hb,hbnd⟩ := weighted_fractionalLikelihood M n ω ht
  obtain ⟨hc,hcenter⟩ := likelihood_fluid_projection M ht
  change IntervalIntegrable B volume 0 t at hb
  change IntervalIntegrable C volume 0 t at hc
  have he (s : ℝ) : r s * (centeredRecord M n ω s M.likelihood - fluctuation M F n ω s (.live F.likelihoodIndex)) =
      sqrt N * ((A s+B s)-C s) := by
    simp only [centeredRecord,fluctuation,observation,centre,F.likelihood_eq,recordAt_likelihood_eq]
    dsimp [N,A,B,C,R,L,Δ,D]; ring
  have hid : fluctuation M F n ω t .evidence - evidenceLiveProjection M F n ω t =
      sqrt N * ((total D n ω k - (g5DeadSum D n ω k + liveRemainder D n ω k)) +
        (w-r t)*L t - (r t*Δ t + ∫ s in 0..t, B s)) := by
    simp only [evidenceLiveProjection,he,intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_sub (ha.add hb) hc,intervalIntegral.integral_add ha hb]
    change sqrt N * (total D n ω k - M.evidence) -
      (r t * (sqrt N * (recordAt M n ω t M.likelihood - fluidRecordMean M t M.likelihood)) + _) = _
    rw [recordAt_likelihood_eq]
    have hg := g5Total_eq_completed_projection M n ω ht
    change g5DeadSum D n ω k + liveRemainder D n ω k = r t * R t + (∫ s in 0..t, A s) + (w-r t)*L t at hg
    change M.evidence = r t * fluidRecordMean M t M.likelihood + ∫ s in 0..t, C s at hcenter
    rw [hg,hcenter]
    change _ = sqrt N * ((total D n ω k - _) + _ - (r t * fractionalLikelihood M n ω t + _))
    dsimp only [R,Δ,B]; ring
  have htotal := total_sub_g5_bounds M n ω k
  have hw := remainingWeight_sub_r_bounds n ht
  have hlive : L t ∈ Icc 0 1 := by
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun _ _ => (M.likelihood_pos _).le) (by positivity)
    · apply (div_le_iff₀ (by positivity : 0 < (n+2:ℝ))).mpr
      exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => M.likelihood_le_one (live D n ω k i))).trans_eq
        (by simp [Label])
  have hlast : (w-r t)*L t ∈ Icc 0 (1/N) :=
    ⟨mul_nonneg hw.1 hlive.1,(mul_le_of_le_one_right hw.1 hlive.2).trans hw.2⟩
  change r t * Δ t + (∫ s in 0..t, B s) ∈ Icc 0 (1/N) at hbnd
  change total D n ω k - (g5DeadSum D n ω k + liveRemainder D n ω k) ∈ Icc 0 (1/N) at htotal
  rw [hid,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  calc
    _ ≤ sqrt N * (2/N) := by
      apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
      apply abs_le.mpr
      rw [show 2/N = 1/N+1/N by ring]
      have hn : 0 ≤ 1/N := by positivity
      constructor <;> linarith only [hn,htotal.1,htotal.2,hlast.1,hlast.2,hbnd.1,hbnd.2]
    _ = 2/sqrt N := by field_simp; nlinarith [sq_sqrt hN.le]


private theorem evidenceIntegrand_regular (M : Model d) (F : Tests M m l)
    (n : ℕ) (H : ℝ) :
    let G (s : ℝ) (ω : Noise M.toSamplerData n) := evidenceIntegrand M (centeredRecord M n ω) s
    Measurable (fun p : Ioo (0:ℝ) H × Noise M.toSamplerData n => G p.1 p.2) ∧
    ∃ B : ℝ, ∀ s ∈ Ioo 0 H, ∀ ω, |G s ω| ≤ B := by
  intro G
  let L := M.likelihood
  let A := Ioo (0:ℝ) H × Noise M.toSamplerData n
  have hL : Measurable L := M.toSamplerData.likelihood_measurable
  have bL (x) : |L x| ≤ 1 := (abs_of_pos (M.likelihood_pos x)).le.trans (M.likelihood_le_one x)
  have ht : Measurable (fun p : A => (p.1:ℝ)) := measurable_subtype_coe.comp measurable_fst
  have hr := continuous_weight.measurable.comp ht
  have hX := measurable_centeredRecord_param M n (ω := fun p : A => p.2) measurable_snd ht
    (f := fun _ => L) (hL.comp measurable_snd)
  have hcut (f : Point d → ℝ) (hf : Measurable f) :
      Measurable (fun p : A => centeredRecord M n p.2 p.1 (cutTest M (r p.1) f)) := by
    apply measurable_centeredRecord_param M n measurable_snd ht
    exact (hf.comp measurable_snd).indicator (measurableSet_lt (M.measurable_mass.comp measurable_snd)
      (hr.comp measurable_fst))
  have hLC : Continuous L := by simpa only [F.likelihood_eq] using F.continuous_base F.likelihoodIndex
  have htrace : Measurable (fun p : A => tau M (r p.1) L) := by
    have hcont : Continuous (fun s : Ioo (0:ℝ) H => liveTraceCoeff M L s) :=
      continuous_iff_continuousAt.mpr fun s => (continuousAt_liveTraceCoeff M hLC bL s.2.1).comp continuous_subtype_val.continuousAt
    simpa only [Function.comp_def,liveTraceCoeff,show ∀ p : A, 0 < (p.1:ℝ) from fun p => p.1.2.1,ite_true]
      using hcont.measurable.comp (measurable_fst (β := Noise M.toSamplerData n))
  have he (s : ℝ) (hs : 0 < s) (ω : Noise M.toSamplerData n) : G s ω =
      r s * (centeredRecord M n ω s L -
        (centeredRecord M n ω s (cutTest M (r s) L) -
        tau M (r s) L * centeredRecord M n ω s (cutTest M (r s) (fun _ => 1)))) := by
    simp [G,evidenceIntegrand,liveProjection,hs.ne',L]
  constructor
  · simp_rw [fun p : A => he p.1 p.1.2.1 p.2]
    exact hr.mul (hX.sub ((hcut L hL).sub (htrace.mul (hcut _ measurable_const))))
  · obtain ⟨U,hU⟩ := recordCut_raw_bound M F n H (.inr F.likelihoodIndex)
    obtain ⟨V,hV⟩ := recordCut_raw_bound M F n H (.inr F.oneIndex)
    refine ⟨2*sqrt (population n)*(1+H)+(U+V),?_⟩
    intro s hs ω
    have hu := hU ω ⟨s,Ioo_subset_Icc_self hs⟩
    have hv := hV ω ⟨s,Ioo_subset_Icc_self hs⟩
    simp only [fluctuation_recordCut_eq_centeredRecord,recordCutTest,F.likelihood_eq,F.one_eq] at hu hv
    rw [he _ hs.1,abs_mul,abs_of_pos (show 0 < r s from exp_pos _)]
    apply (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le))).trans
    apply (abs_sub ..).trans (add_le_add ?_ ((abs_sub ..).trans (add_le_add hu ?_)))
    · exact (abs_centeredRecord_le M n ω hs.1.le hL bL).trans (by rw [mul_one]; gcongr; exact hs.2.le)
    · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (trace_bound M hs.1 bL)).trans hv

/-- The projected evidence integrand is time-integrable on each physical row,
and the integral on the open observation interval is Borel in that row. -/
theorem centeredRecord_evidenceIntegrand_regular (M : Model d) (F : Tests M m l)
    (n : ℕ) (t : ℝ) :
    (∀ ω, IntegrableOn (evidenceIntegrand M (centeredRecord M n ω)) (Ioo 0 t)) ∧
    Measurable (fun ω => ∫ s in Ioo 0 t, evidenceIntegrand M (centeredRecord M n ω) s) := by
  let U := Ioo (0:ℝ) t
  let ρ := volume.comap (Subtype.val : U → ℝ)
  have : IsFiniteMeasure ρ := ⟨by
    rw [show ρ univ = volume U by unfold ρ; rw [comap_subtype_coe_apply measurableSet_Ioo]; simp; rfl]
    simp [U]⟩
  obtain ⟨hm,B,hB⟩ := evidenceIntegrand_regular M F n t
  constructor
  · intro ω
    apply (integrableOn_iff_comap_subtypeVal measurableSet_Ioo).mpr
    exact Integrable.of_bound (hm.comp (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable
      B (ae_of_all _ fun s => hB s s.2 ω)
  · have he (ω) : (∫ s : U, evidenceIntegrand M (centeredRecord M n ω) s ∂ρ) =
        ∫ s in Ioo 0 t, evidenceIntegrand M (centeredRecord M n ω) s :=
      integral_subtype_comap (μ := volume) measurableSet_Ioo _
    simpa only [← he] using (hm.stronglyMeasurable.integral_prod_left' (μ := ρ)).measurable

private theorem liveProjection_eq_corrected_likelihood (M : Model d) (F : Tests M m l) (n : ℕ)
    (ω : Noise M.toSamplerData n) {s : ℝ} (hs : 0 < s) :
    liveProjection M (centeredRecord M n ω) s M.likelihood = correctedCut M F n ω s F.likelihoodIndex := by
  simp only [correctedCut,liveProjection,hs.ne',ite_false]
  have h (i : Fin l) := fluctuation_recordCut_eq_centeredRecord M F n ω s (.inr i)
  simp only [recordCutCoord,recordCutTest] at h
  simp [h,F.likelihood_eq,F.one_eq]

/-- Integrability of the raw record-minus-live likelihood integrand in G5.55
at every fixed physical endpoint, including times between completed events. -/
theorem intervalIntegrable_evidenceLiveIntegrand (M : Model d) (F : Tests M m l) (n : ℕ)
    (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => r s * (centeredRecord M n ω s M.likelihood -
      fluctuation M F n ω s (.live F.likelihoodIndex))) volume 0 t := by
  let X := centeredRecord M n ω
  let V (s) := fluctuation M F n ω s (.live F.likelihoodIndex)
  have hb (x) : |M.likelihood x| ≤ 1 := (abs_of_pos (M.likelihood_pos x)).le.trans (M.likelihood_le_one x)
  have hm : Measurable (fun s : ℝ => X s M.likelihood) :=
    measurable_centeredRecord_param M n measurable_const measurable_id
      (M.toSamplerData.likelihood_measurable.comp measurable_snd)
  have hj : Measurable (completed n) := (measurable_const.mul measurable_id).nat_floor
  have hv : Measurable V :=
    ((((measurable_of_countable (fun j => liveMean M.toSamplerData n ω j (F.base F.likelihoodIndex))).comp hj).sub (continuous_fluidLiveMean_borel M
      (F.continuous_base F.likelihoodIndex).measurable (F.bounded_base _).choose_spec).measurable).const_mul (sqrt (population n)))
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
  have : IsFiniteMeasure (volume.restrict (Ioc 0 t)) := isFiniteMeasure_restrict.mpr (by simp)
  apply Integrable.of_bound (continuous_weight.measurable.mul (hm.sub hv)).aestronglyMeasurable
    (2*sqrt (population n)*(1+t) + 2*sqrt (population n))
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 t) measurableSet_Ioc] with s hs
  change |r s * (_ - _)| ≤ _
  rw [abs_mul,abs_of_pos (show 0 < r s from exp_pos _)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le))).trans
  apply (abs_sub ..).trans (add_le_add ?_ ?_)
  · exact (abs_centeredRecord_le M n ω hs.1.le M.toSamplerData.likelihood_measurable hb).trans (by rw [mul_one]; gcongr; exact hs.2)
  · change |sqrt (population n) * (liveMean _ n ω _ (F.base F.likelihoodIndex) -
      fluidLiveMean M s (F.base F.likelihoodIndex))| ≤ _
    rw [F.likelihood_eq,abs_mul,abs_of_nonneg (sqrt_nonneg _),mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    apply (abs_sub ..).trans
    have hl : |liveMean M.toSamplerData n ω (completed n s) M.likelihood| ≤ 1 := by
      rw [liveMean,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+2),div_le_one (by positivity)]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hb _)).trans_eq (by simp [Label]))
    linarith only [hl, abs_fluidMean_borel_le M hs.1.le hb]

/-- The challenge evidence projection inherits the uniform error of the
likelihood live companion, with the exact-width quadrature cost. -/
theorem completedEvidence_projectField_bound (M : Model d) (F : Tests M m l) (n : ℕ)
    (ω : Noise M.toSamplerData n) {H t : ℝ} (ht : t ∈ Icc 0 H) :
    |fluctuation M F n ω t .evidence - projectField M F (centeredRecord M n ω) t .evidence| ≤
      2/sqrt (population n) + H * supError H (fun v s =>
        fluctuation M F n v s (.live F.likelihoodIndex) - correctedCut M F n v s F.likelihoodIndex) ω := by
  let X := centeredRecord M n ω
  let V (s) := fluctuation M F n ω s (.live F.likelihoodIndex)
  let G := evidenceIntegrand M X
  let E := supError H (fun v s => fluctuation M F n v s (.live F.likelihoodIndex) -
    correctedCut M F n v s F.likelihoodIndex) ω
  have hE : 0 ≤ E := Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
  obtain ⟨C,hC⟩ := live_companion_row_bound M F n H F.likelihoodIndex
  have hpoint (s) (hs : s ∈ Icc 0 H) : |V s - correctedCut M F n ω s F.likelihoodIndex| ≤ E :=
    le_ciSup (f := fun u : ClockInterval H => |V u - correctedCut M F n ω u F.likelihoodIndex|)
      ⟨C,forall_mem_range.mpr (hC ω)⟩ ⟨s,hs⟩
  let A (s) := r s * (X s M.likelihood - V s)
  have hi : IntervalIntegrable A volume 0 t := intervalIntegrable_evidenceLiveIntegrand M F n ω ht.1
  have hg : IntervalIntegrable G volume 0 t := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
    ((centeredRecord_evidenceIntegrand_regular M F n t).1 ω)
  apply (abs_sub_le _ (evidenceLiveProjection M F n ω t) _).trans
  apply add_le_add (abs_completedEvidence_sub_liveProjection M F n ω ht.1)
  change |(r t * X t M.likelihood + ∫ s in 0..t, A s) -
    (r t * X t M.likelihood + ∫ s in Ioo 0 t, G s)| ≤ H*E
  rw [add_sub_add_left_eq_sub,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ht.1,
    ← intervalIntegral.integral_sub hi hg,← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := E) ?_).trans
  · rw [sub_zero,abs_of_nonneg ht.1,mul_comm]; exact mul_le_mul_of_nonneg_right ht.2 hE
  · intro s hs
    rw [uIoc_of_le ht.1] at hs
    change |r s * (X s M.likelihood - V s) - r s * (X s M.likelihood - liveProjection M X s M.likelihood)| ≤ E
    rw [← mul_sub, sub_sub_sub_cancel_left, abs_mul,abs_of_pos (show 0 < r s from exp_pos _),abs_sub_comm]
    apply (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le))).trans
    rw [liveProjection_eq_corrected_likelihood M F n ω hs.1]
    exact hpoint s ⟨hs.1.le,hs.2.trans ht.2⟩


/-- At initialization the completed total is the initial live likelihood mean.
Its fluctuation is already the first term of the evidence projection. -/
theorem completedEvidence_eq_liveProjection_zero (M : Model d) (F : Tests M m l) (n : ℕ)
    (ω : Noise M.toSamplerData n) :
    fluctuation M F n ω 0 .evidence = evidenceLiveProjection M F n ω 0 := by
  have he := (likelihood_fluid_projection M (t := 0) le_rfl).2
  simp only [intervalIntegral.integral_same,add_zero,r,neg_zero,exp_zero,one_mul] at he
  have hL : M.toSamplerData.likelihood = M.likelihood := rfl
  simp [evidenceLiveProjection,fluctuation,observation,centre,centeredRecord,recordAt,completed,
    recordMean,r,total_zero,he,hL]

/-- Original-row comparison of the completed challenge evidence to the
integrated projection of the interacting historical record. Its auxiliary
likelihood test can be used for any choice of reported record coordinates. -/
theorem completedEvidence_projectField_vanishesInL2 (M : Model d) (F : Tests M m l)
    {H : ℝ} (hH : 0 ≤ H) :
    VanishesInL2 M H (fun n ω t =>
      fluctuation M F n ω t .evidence - projectField M F (centeredRecord M n ω) t .evidence) := by
  let A n := supError H (fun ω t => fluctuation M F n ω t (.live F.likelihoodIndex) -
    correctedCut M F n ω t F.likelihoodIndex)
  let μ := runLaw M.toSamplerData
  let a (n : ℕ) := 2/sqrt (population n)
  have ha0 (n) : 0 ≤ a n := by dsimp [a,population]; positivity
  have ha : Tendsto a atTop (𝓝 0) := Tendsto.const_div_atTop (tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)) _
  have hl := live_companion_of_model M F hH F.likelihoodIndex
  have hAm (n) := measurable_sup_live_companion M F n hH F.likelihoodIndex
  have hi n : MemLp (A n) 2 (μ n) :=
    (memLp_two_iff_integrable_sq (hAm n).aestronglyMeasurable).mpr (hl.1 n)
  have hn (n) : errorNorm (μ n) H 2 (fun ω t => fluctuation M F n ω t (.live F.likelihoodIndex) -
      correctedCut M F n ω t F.likelihoodIndex) = lpNorm (A n) 2 (μ n) := by
    rw [errorNorm,← lpNorm_two_sq_eq_integral_sq _ (hAm n),Real.pow_rpow_inv_natCast lpNorm_nonneg (by norm_num)]
  have hAl : Tendsto (fun n => lpNorm (A n) 2 (μ n)) atTop (𝓝 0) := by simpa only [← hn] using hl.2
  apply vanishesInL2_of_uniform_bound M hH _ (fun n => (fun _ => a n) + H • A n)
    (fun n => (memLp_const _).add ((hi n).const_smul H)) _ (fun n ω t ht =>
      completedEvidence_projectField_bound M F n ω ht)
  · intro n
    have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
    have bL (x) : |M.likelihood x| ≤ 1 := (abs_of_pos (M.likelihood_pos x)).le.trans (M.likelihood_le_one x)
    apply measurable_supError_of_right hH
    · intro t _
      have hX := measurable_centeredRecord_param M n (ω := id) measurable_id
        (t := fun _ => t) measurable_const (f := fun _ => M.likelihood) (hL.comp measurable_snd)
      exact (((measurable_total _ n (completed n t)).sub_const M.evidence).const_mul _).sub
        ((hX.const_mul _).add (centeredRecord_evidenceIntegrand_regular M F n t).2)
    · intro ω t ht
      let X := centeredRecord M n ω
      let G := evidenceIntegrand M X
      have hj : Tendsto (fun s => total M.toSamplerData n ω (completed n s)) (𝓝[≥] t)
          (𝓝 (total M.toSamplerData n ω (completed n t))) :=
        tendsto_const_nhds.congr' ((eventually_completed_eq_right n t).mono fun s hs =>
          congrArg (total M.toSamplerData n ω) hs.symm)
      have hmem : Icc 0 H ∈ 𝓝[≥] t := mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
      have hX : ContinuousOn (fun s => X s M.likelihood) (Icc 0 H) :=
        continuousOn_iff_continuous_domRestrict.mpr (continuous_centeredRecord_bounded M n ω hH hL bL)
      have hg := (centeredRecord_evidenceIntegrand_regular M F n H).1 ω
      have hprim := intervalIntegral.continuousOn_primitive_interval'
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hH).mpr hg) left_mem_uIcc
      rw [uIcc_of_le hH] at hprim
      have hprim' : ContinuousOn (fun v => ∫ s in Ioo 0 v, G s) (Icc 0 H) :=
        hprim.congr (fun v hv => by
          change (∫ s in Ioo 0 v, G s) = ∫ s in 0..v, G s
          rw [intervalIntegral.integral_of_le hv.1,integral_Ioc_eq_integral_Ioo])
      exact ((hj.sub_const M.evidence).const_mul _).sub ((continuous_weight.continuousWithinAt.tendsto.mul
        ((hX t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hmem).tendsto).add
        (((hprim' t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hmem).tendsto))
    · exact fun ω => ⟨a n + H*A n ω,fun t ht => completedEvidence_projectField_bound M F n ω ht⟩
  · have h := ha.add (hAl.const_mul H)
    simp only [mul_zero,add_zero] at h
    apply squeeze_zero (fun _ => lpNorm_nonneg) _ h
    intro n
    apply (lpNorm_add_le (memLp_const (a n)) (by norm_num)).trans
    simp [μ,lpNorm_const_smul,Real.norm_of_nonneg hH,Real.norm_of_nonneg (ha0 n)]

end NestedSampling
