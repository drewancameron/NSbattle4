module

public import ParticleGramTarget
public import ParticleDrivingMoments
import all RefreshBracket
import all DirectBirthBracket
import all BorelBirthBracket

/-! # G1. The empirical contribution of initial and newborn products

At each completed event the two responses are tested on the same child at
the right endpoint. The innovation and initialization give the scheduled
driving noise. The prediction error is small in mean even when the test
changes at every event. The raw product remains uncentred in the sum.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview

variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {H t u C D : ℝ} {f g : Point d → ℝ} {U V : ℝ → Point d → ℝ}

theorem RegularCurve.mul (hU : RegularCurve H U) (hV : RegularCurve H V) :
    RegularCurve H (fun s x => U s x * V s x) := by
  obtain ⟨hm,⟨B,hb⟩,hu⟩ := hU
  obtain ⟨hn,⟨C,hc⟩,hv⟩ := hV
  have hu' s hs x := (hb s hs x).trans (le_abs_self B)
  have hv' s hs x := (hc s hs x).trans (le_abs_self C)
  refine ⟨fun s hs => (hm s hs).mul (hn s hs), ⟨|B| * |C|, fun s hs x =>
    (abs_mul _ _).trans_le (mul_le_mul (hu' s hs x) (hv' s hs x) (abs_nonneg _) (abs_nonneg _))⟩, ?_⟩
  intro ε hε
  let η := ε / (|B|+|C|+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨a,ha,h₁⟩ := hu η hη
  obtain ⟨b,hb,h₂⟩ := hv η hη
  refine ⟨min a b, lt_min ha hb, fun s hs t ht h x => ?_⟩
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h
  rw [show U s x * V s x - U t x * V t x =
      U s x * (V s x - V t x) + (U s x - U t x) * V t x by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  apply (add_le_add (mul_le_mul (hu' s hs x) (h₂ s hs t ht h₄ x) (abs_nonneg _) (abs_nonneg _))
    (mul_le_mul (h₁ s hs t ht h₃ x) (hv' t ht x) (abs_nonneg _) hη.le)).trans
  linarith only [hη, show η * (|B|+|C|+1) = ε from div_mul_cancel₀ _ (by positivity)]

theorem RegularCurve.continuousOn_mean (M : Model d) (hU : RegularCurve H U) :
    ContinuousOn (fun s => fluidLiveMean M s (U s)) (Icc 0 H) := by
  obtain ⟨hm,⟨B,hb⟩,hu⟩ := hU
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ,hδ,h₁⟩ := hu (ε/2) (half_pos hε)
  obtain ⟨ρ,hρ,h₂⟩ := Metric.continuousAt_iff.mp
    ((continuous_fluidLiveMean_borel M (hm t ht) (hb t ht)).continuousAt (x := t))
    (ε/2) (half_pos hε)
  refine ⟨min δ ρ, lt_min hδ hρ, fun s hs h => ?_⟩
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h
  have he := abs_fluidMean_diff_borel_le M hs.1 (hm s hs) (hm t ht)
    (hb s hs) (hb t ht) (h₁ s hs t ht h₃)
  have hz := h₂ h₄
  rw [Real.dist_eq] at hz ⊢
  exact (abs_sub_le _ (fluidLiveMean M s (U t)) _).trans_lt (by linarith)

private def endpoint (n j : ℕ) : ℝ := ((j+1:ℕ) : ℝ) / population n

private def predictionError (U : ℝ → Point d → ℝ)
    (n j : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  let s := endpoint n j
  survivorRefreshMean M S.moves (S.live n ω j) (ω.2 j).1 (U s) - fluidLiveMean M s (U s)

private theorem sum_prediction_bound (hH : 0 ≤ H) (hd : S.DriftBound H C)
    (hm : ∀ s ∈ Icc 0 H, Measurable (U s))
    {B : ℝ} (hb : ∀ s ∈ Icc 0 H, ∀ x, |U s x| ≤ B) (n : ℕ) :
    let X := fun ω => (∑ j ∈ Finset.range (completed n H), |predictionError S U n j ω|) / population n
    Integrable X (runLaw M.toSamplerData n) ∧
    (∫ ω, X ω ∂runLaw M.toSamplerData n) ≤ H * (RefreshSchedule.eventDriftRate C n * B) := by
  intro X
  have hn : 0 < population n := by unfold population; positivity
  have hB := (abs_nonneg _).trans (hb 0 ⟨le_rfl,hH⟩ 0)
  have hk : (completed n H : ℝ) ≤ population n * H := Nat.floor_le (mul_nonneg hn.le hH)
  have he (j : ℕ) (hj : j ∈ Finset.range (completed n H)) :
      Integrable (fun ω => |predictionError S U n j ω|) (runLaw M.toSamplerData n) ∧
      (∫ ω, |predictionError S U n j ω| ∂runLaw M.toSamplerData n) ≤
        RefreshSchedule.eventDriftRate C n * B := by
    have hs : ((j:ℝ)+1)/population n ∈ Icc 0 H := by
      refine ⟨by positivity, (div_le_iff₀' hn).mpr ?_⟩
      exact (show (j:ℝ)+1 ≤ completed n H by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)).trans hk
    simpa only [predictionError, endpoint, Nat.cast_add_one] using
      S.event_prediction_error hd n j hs.2 (hm _ hs) (hb _ hs)
  refine ⟨(integrable_finsetSum _ (fun j hj => (he j hj).1)).div_const _, ?_⟩
  unfold X
  rw [integral_div, integral_finsetSum _ (fun j hj => (he j hj).1), div_le_iff₀ hn]
  apply (Finset.sum_le_sum (fun j hj => (he j hj).2)).trans
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hk (show 0 ≤ RefreshSchedule.eventDriftRate C n * B by
    unfold RefreshSchedule.eventDriftRate; positivity)).trans_eq (by ring)

private def rowRaw (U : ℝ → Point d → ℝ) (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  ((∑ a : Label n, U 0 (ω.1 a)) + ∑ j ∈ Finset.range (completed n H),
    U (endpoint n j) (S.birth n ω (j+1))) / population n

private theorem integrable_rowRaw (hH : 0 ≤ H) (hU : RegularCurve H U) (n : ℕ) :
    Integrable (rowRaw S U H n) (runLaw M.toSamplerData n) := by
  obtain ⟨B,hb⟩ := hU.2.1
  have h0 : (0:ℝ) ∈ Icc 0 H := ⟨le_rfl,hH⟩
  apply Integrable.div_const
  apply Integrable.add
  · apply integrable_finsetSum
    intro a _
    exact Integrable.of_bound ((hU.1 0 h0).comp
      ((measurable_pi_apply a).comp measurable_fst)).aestronglyMeasurable B
      (ae_of_all _ fun ω => hb 0 h0 (ω.1 a))
  · apply integrable_finsetSum
    intro j hj
    obtain ⟨hm,bd⟩ := curve_on_event (show H ∈ Icc 0 H from ⟨hH,le_rfl⟩) hU n j hj
    exact (S.borelBirthLaw n j _ hm bd).2.1

private def rightSum (M : Model d) (U : ℝ → Point d → ℝ) (H : ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (completed n H), fluidLiveMean M (endpoint n j) (U (endpoint n j))) /
    population n

private theorem rowRaw_eq (U : ℝ → Point d → ℝ) (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    rowRaw S U H n ω =
      (∫ x, U 0 x ∂M.prior) + rightSum M U H n +
        S.generalDrivingNoise H (U 0) U n ω / Real.sqrt (population n) +
        (∑ j ∈ Finset.range (completed n H), predictionError S U n j ω) / population n := by
  have hn : 0 < population n := by unfold population; positivity
  have h0 : liveMean M.toSamplerData n ω 0 (U 0) =
      (∑ a : Label n, U 0 (ω.1 a)) / population n := rfl
  rw [RefreshSchedule.generalDrivingNoise, h0, add_div (Real.sqrt _ * _),
    mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hn).ne', div_div,
    Real.mul_self_sqrt hn.le]
  simp only [rowRaw, rightSum, predictionError, endpoint, RefreshSchedule.birthInnovation,
    Finset.sum_sub_distrib]
  ring

private theorem rightSum_limit (M : Model d) (hH : 0 ≤ H) (hU : RegularCurve H U) :
    Tendsto (rightSum M U H) atTop (𝓝 (∫ s in Ioo 0 H, fluidLiveMean M s (U s))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_right_sum hH (half_pos hε) (hU.continuousOn_mean M)] with n hn
  rw [dist_comm, Real.dist_eq]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  simpa only [rightSum, endpoint, Nat.cast_add_one, intervalIntegral.integral_of_le hH,
    integral_Ioc_eq_integral_Ioo] using hn ⟨H,hH,le_rfl⟩

private theorem rowRaw_limit (hrev : S.Reversible) (hH : 0 ≤ H) (hU : RegularCurve H U) :
    Tendsto (fun n => ∫ ω, |rowRaw S U H n ω - ((∫ x, U 0 x ∂M.prior) +
      ∫ s in Ioo 0 H, fluidLiveMean M s (U s))| ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  let μ := runLaw M.toSamplerData
  let I := ∫ s in Ioo 0 H, fluidLiveMean M s (U s)
  let X := S.generalDrivingNoise H (U 0) U
  let v : ClockInterval H := ⟨H,hH,le_rfl⟩
  obtain ⟨B,bU⟩ := hU.2.1
  obtain ⟨C,hd⟩ := S.driftBound hrev hH
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hr : Tendsto (RefreshSchedule.eventDriftRate C) atTop (𝓝 0) := by
    unfold RefreshSchedule.eventDriftRate
    simpa only [Function.comp_def,add_zero] using
      (Tendsto.const_div_atTop (Real.tendsto_sqrt_atTop.comp hN)
        |C|).add (Tendsto.const_div_atTop hN 2)
  have hlim : Tendsto (fun n => |rightSum M U H n - I| +
      ((∫ ω, X n ω * X n ω ∂μ n) + 1) / Real.sqrt (population n) +
      H * (RefreshSchedule.eventDriftRate C n * B)) atTop (𝓝 0) := by
    have h₁ := ((rightSum_limit M hH hU).sub_const I).abs
    have h₂ := ((driving_second_moment S hrev v v hU hU).add_const 1).div_atTop
      (Real.tendsto_sqrt_atTop.comp hN)
    simpa [v, X, μ, I, Function.comp_def] using (h₁.add h₂).add ((hr.mul_const B).const_mul H)
  apply squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) _ hlim
  intro n
  have hn : 0 < population n := by unfold population; positivity
  have hrn := Real.sqrt_pos.mpr hn
  let E := fun ω => (∑ j ∈ Finset.range (completed n H), |predictionError S U n j ω|) / population n
  obtain ⟨hiE,hE⟩ := sum_prediction_bound S hH hd hU.1 bU n
  have hiX : Integrable (fun ω => X n ω * X n ω) (μ n) :=
    (driving_memLp S v.2 hU n).integrable_mul (driving_memLp S v.2 hU n)
  have hiY : Integrable (fun ω => (X n ω * X n ω + 1) / Real.sqrt (population n)) (μ n) :=
    (hiX.add (integrable_const _)).div_const _
  let a := |rightSum M U H n - I|
  calc
    _ ≤ ∫ ω, a + (X n ω * X n ω + 1) / Real.sqrt (population n) + E ω ∂μ n := by
      apply integral_mono ((integrable_rowRaw S hH hU n).sub (integrable_const _)).abs
        (((integrable_const _).add hiY).add hiE)
      intro ω
      simp only [Pi.sub_apply, Pi.add_apply]
      rw [rowRaw_eq]
      change |(∫ x, U 0 x ∂M.prior) + rightSum M U H n + X n ω / Real.sqrt (population n) +
        _ - ((∫ x, U 0 x ∂M.prior) + I)| ≤ _
      rw [add_sub_right_comm, add_sub_right_comm, add_sub_add_left_eq_sub]
      apply (abs_add_le _ _).trans
      apply add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_
      · rw [abs_div,abs_of_pos hrn]
        apply div_le_div_of_nonneg_right _ hrn.le
        nlinarith only [sq_nonneg (|X n ω|-1), sq_abs (X n ω), abs_nonneg (X n ω)]
      · rw [abs_div,abs_of_pos hn]
        exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hn.le
    _ ≤ _ := by
      have hiA : Integrable (fun ω => a + (X n ω * X n ω + 1) / Real.sqrt (population n)) (μ n) :=
        (integrable_const a).add hiY
      unfold E
      rw [integral_add hiA hiE, integral_add (integrable_const _) hiY,
        integral_div, integral_add hiX (integrable_const _)]
      simp only [integral_const,probReal_univ,one_smul]
      exact add_le_add le_rfl hE

/-- Initial and common newborn products in the two-time family recursion. -/
def familyProduct (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (f : Point d → ℝ) (u : ℝ) (g : Point d → ℝ) : ℝ :=
  let U s := refreshBackward M S.moves s t (cutTest M (r t) f)
  let V s := refreshBackward M S.moves s u (cutTest M (r u) g)
  ((∑ a : Label n, U 0 (ω.1 a) * V 0 (ω.1 a)) +
    ∑ j ∈ Finset.range (completed n (min t u)),
      let s := ((j+1:ℕ) : ℝ) / population n
      U s (S.birth n ω (j+1)) * V s (S.birth n ω (j+1))) / population n

private theorem response_curve (ht : 0 ≤ t) (h : H ≤ t) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ C) :
    RegularCurve H (fun s => refreshBackward M S.moves s t (cutTest M (r t) f)) := by
  have hm : Measurable (cutTest M (r t) f) :=
    Measurable.ite (measurableSet_lt M.measurable_mass measurable_const) hf measurable_const
  have hb (x) : |cutTest M (r t) f x| ≤ C := by
    unfold cutTest
    split
    · exact bf x
    · simpa using (abs_nonneg _).trans (bf x)
  obtain ⟨hn,⟨B,b⟩,hu⟩ := S.backward_testCurve_on_horizon
    (H := t) ⟨t,ht,le_rfl⟩ _ hm ⟨C,hb⟩
  have hsub : Icc 0 H ⊆ Icc 0 t := Icc_subset_Icc_right h
  refine ⟨fun s hs => hn s (hsub hs), ⟨B,fun s hs => b s (hsub hs)⟩, fun ε hε => ?_⟩
  obtain ⟨δ,hδ,he⟩ := hu ε hε
  exact ⟨δ,hδ,fun s hs v hv => he s (hsub hs) v (hsub hv)⟩

theorem integrable_familyProduct (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D)
    (n : ℕ) :
    Integrable (fun ω => familyProduct S n ω t f u g) (runLaw M.toSamplerData n) :=
  integrable_rowRaw S (le_min ht hu) ((response_curve S ht (min_le_left t u) hf bf).mul
    (response_curve S hu (min_le_right t u) hg bg)) n

/-- The raw empirical products converge in row L¹ to the cut covariance
plus the correction for the common mean at initialization and each birth. -/
theorem familyProduct_limit (hrev : S.Reversible) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    Tendsto (fun n => ∫ ω, |familyProduct S n ω t f u g -
      (refreshXiCov M S.moves t (cutTest M (r t) f) u (cutTest M (r u) g) +
        (1 + min t u) * (fluidLiveMean M t f * fluidLiveMean M u g))| ∂runLaw M.toSamplerData n)
      atTop (𝓝 0) := by
  rw [← (family_target_raw S hrev ht hu hf hg bf bg).2.2]
  simpa only [familyProduct, rowRaw, endpoint] using
    rowRaw_limit S hrev (le_min ht hu) ((response_curve S ht (min_le_left t u) hf bf).mul
    (response_curve S hu (min_le_right t u) hg bg))

end ParticleReview
