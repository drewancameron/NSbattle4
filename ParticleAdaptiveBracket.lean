module

public import ParticleAdaptiveDrift
public import BorelBirthBracket
import all DirectBirthBracket
import CenteredClassDrift
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # G2T.19–20 on the adaptive rows from the G3.44 drift bound

The prediction is made after the order at event k+1 is revealed. The tower
to the completed history retains any variability among tied victims. The
condition is uniform in deterministic tests but requires no random supremum
over those tests. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Filter Topology
open scoped ENNReal
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

section
variable {H C : ℝ} (hdft : S.DriftBound H C)
include hdft

private theorem event_prediction_error (n k : ℕ)
    (hk : ((k:ℝ)+1)/population n ≤ H) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (bf : ∀ x, |f x| ≤ B) :
    let D := M.toSamplerData
    let E := fun ω : Noise D n => |S.predict n k f ω -
      fluidLiveMean M (((k:ℝ)+1)/population n) f|
    Integrable E (runLaw D n) ∧ (∫ ω, E ω ∂runLaw D n) ≤ RefreshSchedule.eventDriftRate C n * B := by
  intro D E
  let μ := runLaw D n
  let s := (k:ℝ)/population n
  let t := ((k:ℝ)+1)/population n
  have hN : 0 < population n := by unfold population; positivity
  have hB := (abs_nonneg _).trans (bf 0)
  have hs : 0 ≤ s := by unfold s; positivity
  have hst : s < t := div_lt_div_of_pos_right (by linarith) hN
  let X := fun ω => S.recordPredictiveDrift H n ω s f
  obtain ⟨hm,hd⟩ := hdft n ⟨hs,hst.le.trans hk⟩ hf bf
  have hi : Integrable E μ :=
    ((S.borelBirthLaw n k f hf ⟨_,bf⟩).2.2.1.sub
      (integrable_const _)).abs
  have hX : (∫ ω, ‖X ω‖ ∂μ) ≤ |C| * B := by
    rw [← lpNorm_one_eq_integral_norm hm.aestronglyMeasurable]
    exact (ENNReal.toReal_mono hm.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))).trans
        (hd.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hB))
  have hiX := (hm.integrable (by norm_num)).norm.div_const (Real.sqrt (population n))
  refine ⟨hi, (integral_mono hi (hiX.add (integrable_const (2*B*(t-s)))) ?_).trans ?_⟩
  · intro ω
    apply (abs_sub_le _ (fluidLiveMean M s f) _).trans
    refine add_le_add ?_ (abs_fluidLiveMean_time_sub_le M hs hst.le hf bf)
    simp only [Real.norm_eq_abs, recordPredictiveDrift,
      ite_eq_right (show ¬(s = H ∧ population n * H = completed n H) from
        fun h => (hst.trans_le hk).ne h.1), abs_mul, abs_of_pos (Real.sqrt_pos.mpr hN),
      mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hN).ne', s, completed_grid, le_refl]
  · simp only [Pi.add_apply]
    rw [integral_add hiX (integrable_const _), integral_div, integral_const,
      probReal_univ, one_smul]
    apply (add_le_add (div_le_div_of_nonneg_right hX (Real.sqrt_nonneg _)) le_rfl).trans_eq
    dsimp [RefreshSchedule.eventDriftRate,s,t]
    ring

/-- One event, for arbitrary deterministic tests at that event. The bound is
uniform in the event index and uses no time regularity. -/
theorem completed_event_covariance_error_of_drift (n k : ℕ)
    (hk : ((k:ℝ)+1)/population n ≤ H) {f g : Point d → ℝ} (hf : Measurable f)
    (hg : Measurable g) {B : ℝ} (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ B) :
    let D := M.toSamplerData
    (∫ ω, |(runLaw D n)[S.birthInnovation n k f * S.birthInnovation n k g
      | completedFiltration D n k] ω -
      testCov (fluidLiveMean M (((k:ℝ)+1)/population n)) f g| ∂runLaw D n) ≤
      3 * B * B * RefreshSchedule.eventDriftRate C n := by
  intro D
  let μ := runLaw D n
  let m := completedFiltration D n k
  let s := ((k:ℝ)+1)/population n
  let A := fluidLiveMean M s
  let V := testCov A f g
  let P := S.birthPredictableCov n k f g
  have hB := (abs_nonneg _).trans (bf 0)
  have hs : 0 ≤ s := by unfold s population; positivity
  have bfg (x : Point d) : |(f*g) x| ≤ B*B :=
    (abs_mul _ _).trans_le (mul_le_mul (bf x) (bg x) (abs_nonneg _) hB)
  have hi : Integrable P μ := integrable_condExp.congr
    (S.condExp_birthInnovation_mul n k f g hf hg ⟨_,bf⟩ ⟨_,bg⟩)
  have ht := S.condExp_birthInnovation_mul_completed n k f g hf hg ⟨_,bf⟩ ⟨_,bg⟩
  have hsub := condExp_sub hi (integrable_const V) m
  refine le_trans (b := ∫ ω, |P ω - V| ∂μ) ?_ ?_
  · refine le_trans (b := ∫ ω, |μ[P - (fun _ => V) | m] ω| ∂μ)
      (le_of_eq (integral_congr_ae ?_)) (integral_abs_condExp_le _)
    filter_upwards [ht, hsub] with ω h₁ h₂
    rw [h₁, h₂, Pi.sub_apply, condExp_const ((completedFiltration D n).le k)]
  obtain ⟨ifg,hfg⟩ := S.event_prediction_error hdft n k hk (hf.mul hg) bfg
  obtain ⟨if',hf'⟩ := S.event_prediction_error hdft n k hk hf bf
  obtain ⟨ig,hg'⟩ := S.event_prediction_error hdft n k hk hg bg
  refine (integral_mono (hi.sub (integrable_const V)).abs
    (ifg.add ((ig.const_mul B).add (if'.const_mul B))) ?_).trans ?_
  · intro ω
    let p (a : Point d → ℝ) := S.predict n k a ω
    change |(p (f*g)-p f*p g)-(A (f*g)-A f*A g)| ≤
      |p (f*g)-A (f*g)| + (B*|p g-A g| + B*|p f-A f|)
    rw [show (p (f*g)-p f*p g)-(A (f*g)-A f*A g) =
      (p (f*g)-A (f*g))-(p f*(p g-A g)+A g*(p f-A f)) by ring]
    refine (abs_sub _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans ?_))
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (S.abs_predict_le n k bf ω) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (abs_fluidMean_borel_le M hs bg) (abs_nonneg _))
  · simp only [Pi.add_apply]
    erw [integral_add ifg ((ig.const_mul B).add (if'.const_mul B)),
      integral_add (ig.const_mul B) (if'.const_mul B), integral_const_mul, integral_const_mul]
    exact (add_le_add hfg (add_le_add (mul_le_mul_of_nonneg_left hg' hB)
      (mul_le_mul_of_nonneg_left hf' hB))).trans_eq (by ring)

/-- Summed absolute discrepancies of the completed conditional cross moments
from their deterministic event-time live covariances vanish after division by
the population. The diagonal specialization gives the variance discrepancy. -/
theorem completed_event_covariance_L1_of_drift (hH : 0 ≤ H)
    (f g : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    (hg : ∀ s ∈ Icc 0 H, Measurable (g s)) {B : ℝ}
    (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (bg : ∀ s ∈ Icc 0 H, ∀ x, |g s x| ≤ B)
    (u : ClockInterval H) :
    let D := M.toSamplerData
    Tendsto (fun n => (∑ k ∈ Finset.range (completed n u),
      let s := ((k:ℝ)+1)/population n
      ∫ ω, |(runLaw D n)[S.birthInnovation n k (f s) * S.birthInnovation n k (g s)
        | completedFiltration D n k] ω - testCov (fluidLiveMean M s) (f s) (g s)| ∂runLaw D n)
      / population n) atTop (𝓝 0) := by
  intro D
  have hB := (abs_nonneg _).trans (bf 0 ⟨le_rfl,hH⟩ 0)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hr : Tendsto (RefreshSchedule.eventDriftRate C) atTop (𝓝 0) := by
    unfold RefreshSchedule.eventDriftRate
    simpa only [Function.comp_def,add_zero] using
      (Tendsto.const_div_atTop (Real.tendsto_sqrt_atTop.comp hN)
        |C|).add (Tendsto.const_div_atTop hN 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => H * (3*B*B*RefreshSchedule.eventDriftRate C n)) atTop (𝓝 0) by
      simpa using (hr.const_mul (3*B*B)).const_mul H)
  · exact fun n => div_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _)
      (by unfold population; positivity)
  intro n
  have hn : 0 < population n := by unfold population; positivity
  have hc : (completed n u : ℝ) ≤ population n*H :=
    (Nat.floor_le (mul_nonneg hn.le u.2.1)).trans (mul_le_mul_of_nonneg_left u.2.2 hn.le)
  have he (k : ℕ) (hk : k ∈ Finset.range (completed n u)) :
      ((k:ℝ)+1)/population n ∈ Icc 0 H := by
    refine ⟨by positivity,(div_le_iff₀ hn).mpr ?_⟩
    rw [mul_comm]
    exact le_trans (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk) :
      (k:ℝ)+1 ≤ completed n u) hc
  rw [div_le_iff₀ hn]
  apply (Finset.sum_le_sum (s := Finset.range (completed n u)) fun k hk =>
    S.completed_event_covariance_error_of_drift hdft n k (he k hk).2
      (hf _ (he k hk)) (hg _ (he k hk)) (bf _ (he k hk)) (bg _ (he k hk))).trans
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (show 0 ≤ 3*B*B*RefreshSchedule.eventDriftRate C n by
    unfold RefreshSchedule.eventDriftRate; positivity)).trans_eq (by ring)

/-- Uniform completed-history bracket convergence for right-endpoint tests,
using the sum of absolute errors as a common bound for all prefixes. -/
theorem completedBorelTimeBirthBracketLLN_right_of_drift (hH : 0 ≤ H)
    (f g : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    (hg : ∀ s ∈ Icc 0 H, Measurable (g s)) {B : ℝ}
    (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (bg : ∀ s ∈ Icc 0 H, ∀ x, |g s x| ≤ B)
    (uf : UniformTimeTest H f) (ug : UniformTimeTest H g) {ε : ℝ} (hε : 0 < ε) :
    let D := M.toSamplerData
    Tendsto (fun n => runLaw D n {ω | ∃ t : ClockInterval H, ε ≤
      |(∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) (f s) (g s)) -
        (∑ k ∈ Finset.range (completed n t), (runLaw D n)[S.birthInnovation n k
          (f ((k+1 : ℕ) / population n)) * S.birthInnovation n k (g ((k+1 : ℕ) / population n))
          | completedFiltration D n k] ω) / population n|}) atTop (𝓝 0) := by
  intro D
  let u : ClockInterval H := ⟨H,hH,le_rfl⟩
  let μ := runLaw D
  let T (n k : ℕ) := ((k:ℝ)+1)/population n
  let V s := testCov (fluidLiveMean M s) (f s) (g s)
  let Q n k := (μ n)[S.birthInnovation n k (f (T n k)) * S.birthInnovation n k (g (T n k))
    | completedFiltration D n k]
  let E n k ω := |Q n k ω - V (T n k)|
  let X n ω := (∑ k ∈ Finset.range (completed n u), E n k ω)/population n
  have hi n k : Integrable (E n k) (μ n) :=
    (integrable_condExp.sub (integrable_const _)).abs
  have hX : Tendsto (fun n => ∫ ω, X n ω ∂μ n) atTop (𝓝 0) := by
    simp only [X,integral_div,integral_finsetSum _ (fun k _ => hi _ k)]
    exact S.completed_event_covariance_L1_of_drift hdft hH f g hf hg bf bg u
  have ht : Tendsto (fun n => ENNReal.ofReal ((∫ ω, X n ω ∂μ n)/(ε/2))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hX.div_const (ε/2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [eventually_right_sum hH (half_pos hε)
    (continuousOn_event_covariance M hH f g hf hg bf bg uf ug)] with n hn
  have hN : 0 < population n := by unfold population; positivity
  refine le_trans (b := μ n {ω | ε/2 ≤ X n ω}) (measure_mono ?_) ?_
  · rintro ω ⟨t,ht⟩
    simp only [Nat.cast_add,Nat.cast_one] at ht
    let I := ∫ s in 0..(t:ℝ), V s
    let L := (∑ k ∈ Finset.range (completed n t), V (T n k))/population n
    let R := (∑ k ∈ Finset.range (completed n t), Q n k ω)/population n
    change ε ≤ |I-R| at ht
    have hd : |R-L| ≤ X n ω := by
      unfold R L X
      rw [← sub_div,abs_div,abs_of_pos hN,← Finset.sum_sub_distrib]
      apply div_le_div_of_nonneg_right _ hN.le
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.floor_mono (mul_le_mul_of_nonneg_left t.2.2 hN.le)))
        fun _ _ _ => abs_nonneg _
    have hL : |I-L| ≤ ε/2 := hn t
    rw [abs_sub_comm] at hd
    change ε/2 ≤ X n ω
    linarith only [ht,hL,hd,abs_sub_le I L R]
  · rw [← ofReal_measureReal (μ := μ n)]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ (half_pos hε),mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω =>
      div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hN.le)
      ((integrable_finsetSum _ (fun k _ => hi n k)).div_const _) _

end

variable {P : Type} (W : WalkFamily M P) {H : ℝ} (E : S.Envelope H) (hsel : S.Selects W H)
include E hsel

/-- No time regularity is needed for the sum of the absolute event errors. -/
theorem completed_event_covariance_L1 (hH : 0 ≤ H)
    (f g : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    (hg : ∀ s ∈ Icc 0 H, Measurable (g s)) {B : ℝ}
    (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (bg : ∀ s ∈ Icc 0 H, ∀ x, |g s x| ≤ B)
    (u : ClockInterval H) :
    let D := M.toSamplerData
    Tendsto (fun n => (∑ k ∈ Finset.range (completed n u),
      let s := ((k:ℝ)+1)/population n
      ∫ ω, |(runLaw D n)[S.birthInnovation n k (f s) * S.birthInnovation n k (g s)
        | completedFiltration D n k] ω - testCov (fluidLiveMean M s) (f s) (g s)| ∂runLaw D n)
      / population n) atTop (𝓝 0) := by
  obtain ⟨_,hd⟩ := S.driftBound W E hsel hH
  exact S.completed_event_covariance_L1_of_drift hd hH f g hf hg bf bg u

/-- The right-endpoint bracket converges uniformly over all prefixes in probability. -/
theorem completedBorelTimeBirthBracketLLN_right (hH : 0 ≤ H)
    (f g : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    (hg : ∀ s ∈ Icc 0 H, Measurable (g s)) {B : ℝ}
    (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (bg : ∀ s ∈ Icc 0 H, ∀ x, |g s x| ≤ B)
    (uf : UniformTimeTest H f) (ug : UniformTimeTest H g) {ε : ℝ} (hε : 0 < ε) :
    let D := M.toSamplerData
    Tendsto (fun n => runLaw D n {ω | ∃ t : ClockInterval H, ε ≤
      |(∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) (f s) (g s)) -
        (∑ k ∈ Finset.range (completed n t), (runLaw D n)[S.birthInnovation n k
          (f ((k+1 : ℕ) / population n)) * S.birthInnovation n k (g ((k+1 : ℕ) / population n))
          | completedFiltration D n k] ω) / population n|}) atTop (𝓝 0) := by
  obtain ⟨_,hd⟩ := S.driftBound W E hsel hH
  exact S.completedBorelTimeBirthBracketLLN_right_of_drift hd hH f g hf hg bf bg uf ug hε

/-- Simultaneously over every pair of a finite family of deterministic
bounded Borel marks, including repeats, and over observation times in [0,H].
The integrated target is the covariance of the fluid live distribution. -/
theorem completedBirthBracketLLN_finite (hH : 0 ≤ H) {ι : Type*} [Fintype ι]
    (F : ι → Point d → ℝ) (hf : ∀ i, Measurable (F i)) (hb : ∀ i, ∃ B : ℝ, ∀ x, |F i x| ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    let D := M.toSamplerData
    Tendsto (fun n => runLaw D n {ω | ∃ i j, ∃ t : ClockInterval H, ε ≤
      |(∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) (F i) (F j)) -
        (∑ k ∈ Finset.range (completed n t), (runLaw D n)[S.birthInnovation n k (F i) *
          S.birthInnovation n k (F j) | completedFiltration D n k] ω) / population n|})
      atTop (𝓝 0) := by
  intro D
  let A (n : ℕ) (z : ι × ι) : Set (Noise D n) := {ω | ∃ t : ClockInterval H, ε ≤
      |(∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) (F z.1) (F z.2)) -
        (∑ k ∈ Finset.range (completed n t), (runLaw D n)[S.birthInnovation n k (F z.1) *
          S.birthInnovation n k (F z.2) | completedFiltration D n k] ω) / population n|}
  have hu i : UniformTimeTest H (fun _ => F i) :=
    fun _ h => ⟨1, zero_lt_one, fun _ _ _ _ _ _ => by simpa using h.le⟩
  have ht (z : ι × ι) : Tendsto (fun n => runLaw D n (A n z)) atTop (𝓝 0) := by
    obtain ⟨Bi,hi⟩ := hb z.1
    obtain ⟨Bj,hj⟩ := hb z.2
    exact S.completedBorelTimeBirthBracketLLN_right W E hsel hH (fun _ => F z.1) (fun _ => F z.2)
      (fun _ _ => hf _) (fun _ _ => hf _) (B := max Bi Bj)
      (fun _ _ x => (hi x).trans (le_max_left ..)) (fun _ _ x => (hj x).trans (le_max_right ..))
      (hu _) (hu _) hε
  have hs : Tendsto (fun n => ∑ z, runLaw D n (A n z)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun z _ => ht z)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => bot_le)
  intro n
  refine le_trans (measure_mono ?_) (measure_iUnion_fintype_le _ (A n))
  rintro ω ⟨i,j,h⟩
  exact mem_iUnion.mpr ⟨(i,j),h⟩

end ParticleReview.AdaptiveRule
