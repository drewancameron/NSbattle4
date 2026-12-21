module

import all BorelBirthBracket
public import DriftCoordinateMoment
import EvidenceProjection
import CenteredClassDrift
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # Direct completed-history birth brackets from G3.44

The tower averages over the deletion permutation, even if tied labels give
different conditional predictions. All estimates concern the physical rows.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace NestedSampling
variable {d : ℕ}

def eventDriftRate (M : Model d) (H : ℝ) (n : ℕ) :=
  |driftCoordinateMomentBound M H| / Real.sqrt (population n) + 2 / population n

private theorem event_prediction_error (M : Model d) (n k : ℕ) {H : ℝ}
    (hk : ((k:ℝ)+1)/population n ≤ H) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (bf : ∀ x, |f x| ≤ B) :
    let D := M.toSamplerData
    let E := fun ω : Noise D n => |survivorBirthMean D (live D n ω k) (ω.2 k).1 f -
      fluidLiveMean M (((k:ℝ)+1)/population n) f|
    Integrable E (runLaw D n) ∧ (∫ ω, E ω ∂runLaw D n) ≤ eventDriftRate M H n * B := by
  intro D E
  let μ := runLaw D n
  let s := (k:ℝ)/population n
  let t := ((k:ℝ)+1)/population n
  have hN : 0 < population n := by unfold population; positivity
  have hB := (abs_nonneg _).trans (bf 0)
  have hs : 0 ≤ s := by unfold s; positivity
  have hst : s < t := div_lt_div_of_pos_right (by linarith) hN
  let X := fun ω => recordPredictiveDrift M H n ω s f
  obtain ⟨hm,hd⟩ := recordPredictiveDrift_moment M n ⟨hs,hst.le.trans hk⟩ hf bf
  have hi : Integrable E μ :=
    ((integrable_condExp.congr (condExp_birth D n k f hf ⟨_,bf⟩)).sub
      (integrable_const _)).abs
  have hX : (∫ ω, ‖X ω‖ ∂μ) ≤ |driftCoordinateMomentBound M H| * B := by
    rw [← lpNorm_one_eq_integral_norm hm.aestronglyMeasurable]
    exact (ENNReal.toReal_mono hm.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))).trans
        (hd.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hB))
  have hiX := (hm.integrable (by norm_num)).norm.div_const (Real.sqrt (population n))
  refine ⟨hi, (integral_mono hi (hiX.add (integrable_const (2*B*(t-s)))) ?_).trans ?_⟩
  · intro ω
    apply (abs_sub_le _ (fluidLiveMean M s f) _).trans
    refine add_le_add ?_ (abs_fluidLiveMean_time_sub_le M hs hst.le hf bf)
    simp only [D, Real.norm_eq_abs, recordPredictiveDrift,
      ite_eq_right (show ¬(s = H ∧ population n * H = completed n H) from
        fun h => (hst.trans_le hk).ne h.1), abs_mul, abs_of_pos (Real.sqrt_pos.mpr hN),
      mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hN).ne', s, completed_grid, le_refl]
  · simp only [Pi.add_apply]
    rw [integral_add hiX (integrable_const _), integral_div, integral_const,
      probReal_univ, one_smul]
    apply (add_le_add (div_le_div_of_nonneg_right hX (Real.sqrt_nonneg _)) le_rfl).trans_eq
    dsimp [eventDriftRate,s,t]
    ring

/-- One event, for arbitrary deterministic tests at that event. The bound is
uniform in the event index and uses no time regularity. -/
theorem completed_event_covariance_error_of_drift (M : Model d) (n k : ℕ) {H : ℝ}
    (hk : ((k:ℝ)+1)/population n ≤ H) {f g : Point d → ℝ} (hf : Measurable f)
    (hg : Measurable g) {B : ℝ} (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ B) :
    let D := M.toSamplerData
    (∫ ω, |(runLaw D n)[birthInnovation D n k f * birthInnovation D n k g
      | completedFiltration D n k] ω -
      testCov (fluidLiveMean M (((k:ℝ)+1)/population n)) f g| ∂runLaw D n) ≤
      3 * B * B * eventDriftRate M H n := by
  intro D
  let μ := runLaw D n
  let m := completedFiltration D n k
  let s := ((k:ℝ)+1)/population n
  let A := fluidLiveMean M s
  let V := testCov A f g
  let P := birthPredictableCov D n k f g
  have hB := (abs_nonneg _).trans (bf 0)
  have hs : 0 ≤ s := by unfold s population; positivity
  have bfg (x : Point d) : |(f*g) x| ≤ B*B :=
    (abs_mul _ _).trans_le (mul_le_mul (bf x) (bg x) (abs_nonneg _) hB)
  have hi : Integrable P μ := integrable_condExp.congr
    (condExp_birthInnovation_mul D n k f g hf hg ⟨_,bf⟩ ⟨_,bg⟩)
  have ht := condExp_birthInnovation_mul_completed D n k f g hf hg ⟨_,bf⟩ ⟨_,bg⟩
  have hsub := condExp_sub hi (integrable_const V) m
  refine le_trans (b := ∫ ω, |P ω - V| ∂μ) ?_ ?_
  · refine le_trans (b := ∫ ω, |μ[P - (fun _ => V) | m] ω| ∂μ)
      (le_of_eq (integral_congr_ae ?_)) (integral_abs_condExp_le _)
    filter_upwards [ht, hsub] with ω h₁ h₂
    rw [h₁, h₂, Pi.sub_apply, condExp_const ((completedFiltration D n).le k)]
  obtain ⟨ifg,hfg⟩ := event_prediction_error M n k hk (hf.mul hg) bfg
  obtain ⟨if',hf'⟩ := event_prediction_error M n k hk hf bf
  obtain ⟨ig,hg'⟩ := event_prediction_error M n k hk hg bg
  refine (integral_mono (hi.sub (integrable_const V)).abs
    (ifg.add ((ig.const_mul B).add (if'.const_mul B))) ?_).trans ?_
  · intro ω
    let p := survivorBirthMean D (live D n ω k) (ω.2 k).1
    change |(p (f*g)-p f*p g)-(A (f*g)-A f*A g)| ≤
      |p (f*g)-A (f*g)| + (B*|p g-A g| + B*|p f-A f|)
    rw [show (p (f*g)-p f*p g)-(A (f*g)-A f*A g) =
      (p (f*g)-A (f*g))-(p f*(p g-A g)+A g*(p f-A f)) by ring]
    refine (abs_sub _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans ?_))
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (abs_survivorBirthMean_le D _ _ _ bf) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (abs_fluidMean_borel_le M hs bg) (abs_nonneg _))
  · simp only [Pi.add_apply]
    erw [integral_add ifg ((ig.const_mul B).add (if'.const_mul B)),
      integral_add (ig.const_mul B) (if'.const_mul B), integral_const_mul, integral_const_mul]
    exact (add_le_add hfg (add_le_add (mul_le_mul_of_nonneg_left hg' hB)
      (mul_le_mul_of_nonneg_left hf' hB))).trans_eq (by ring)

/-- Summed absolute discrepancies of the completed conditional cross moments
from their deterministic event-time live covariances vanish after division by
the population. The diagonal specialization gives the variance discrepancy. -/
theorem completed_event_covariance_L1_of_drift (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (f g : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    (hg : ∀ s ∈ Icc 0 H, Measurable (g s)) {B : ℝ}
    (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (bg : ∀ s ∈ Icc 0 H, ∀ x, |g s x| ≤ B)
    (_uf : UniformTimeTest H f) (_ug : UniformTimeTest H g) (u : ClockInterval H) :
    let D := M.toSamplerData
    Tendsto (fun n => (∑ k ∈ Finset.range (completed n u),
      let s := ((k:ℝ)+1)/population n
      ∫ ω, |(runLaw D n)[birthInnovation D n k (f s) * birthInnovation D n k (g s)
        | completedFiltration D n k] ω - testCov (fluidLiveMean M s) (f s) (g s)| ∂runLaw D n)
      / population n) atTop (𝓝 0) := by
  intro D
  have hB := (abs_nonneg _).trans (bf 0 ⟨le_rfl,hH⟩ 0)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hr : Tendsto (eventDriftRate M H) atTop (𝓝 0) := by
    unfold eventDriftRate
    simpa only [Function.comp_def,add_zero] using
      (Tendsto.const_div_atTop (Real.tendsto_sqrt_atTop.comp hN)
        |driftCoordinateMomentBound M H|).add (Tendsto.const_div_atTop hN 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => H * (3*B*B*eventDriftRate M H n)) atTop (𝓝 0) by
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
    completed_event_covariance_error_of_drift M n k (he k hk).2
      (hf _ (he k hk)) (hg _ (he k hk)) (bf _ (he k hk)) (bg _ (he k hk))).trans
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (show 0 ≤ 3*B*B*eventDriftRate M H n by
    unfold eventDriftRate; positivity)).trans_eq (by ring)

-- Isolate the deterministic continuity argument from BorelBirthBracket.
private theorem continuousOn_event_covariance (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (f g : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    (hg : ∀ s ∈ Icc 0 H, Measurable (g s)) {B : ℝ}
    (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (bg : ∀ s ∈ Icc 0 H, ∀ x, |g s x| ≤ B)
    (uf : UniformTimeTest H f) (ug : UniformTimeTest H g) :
    ContinuousOn (fun s => testCov (fluidLiveMean M s) (f s) (g s)) (Icc 0 H) := by
  let V (s u : ℝ) := testCov (fluidLiveMean M s) (f u) (g u)
  have hB : 0 ≤ B := (abs_nonneg _).trans (bf 0 ⟨le_rfl,hH⟩ 0)
  have moduli (η : ℝ) (hη : 0 < η) : ∃ ρ > 0, ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H,
      dist s t < ρ → (∀ x, |f s x-f t x| ≤ η) ∧ (∀ x, |g s x-g t x| ≤ η) := by
    obtain ⟨a, ha, fa⟩ := uf η hη
    obtain ⟨b, hb, gb⟩ := ug η hη
    exact ⟨min a b, lt_min ha hb, fun s hs t ht h =>
      ⟨fa s hs t ht (lt_min_iff.mp h).1, gb s hs t ht (lt_min_iff.mp h).2⟩⟩
  have hV (c : ℝ) (hc : c ∈ Icc 0 H) : Continuous (fun s => V s c) := by
    have bfg (x : Point d) : |(f c*g c) x| ≤ B*B :=
      (abs_mul _ _).trans_le (mul_le_mul (bf c hc x) (bg c hc x) (abs_nonneg _) hB)
    exact (continuous_fluidLiveMean_borel M ((hf c hc).mul (hg c hc)) bfg).sub
      ((continuous_fluidLiveMean_borel M (hf c hc) (bf c hc)).mul
       (continuous_fluidLiveMean_borel M (hg c hc) (bg c hc)))
  have hmodV {s t : ℝ} (hs : s ∈ Icc 0 H) (ht : t ∈ Icc 0 H) {η : ℝ} (hη : 0 ≤ η)
      (e : (∀ x, |f s x-f t x| ≤ η) ∧ (∀ x, |g s x-g t x| ≤ η)) :
      |V s s - V s t| ≤ 4*B*η :=
    abs_fluidCov_sub_le M hs.1 (hf s hs) (hg s hs) (hf t ht) (hg t ht) hB hη
      (bf s hs) (bg s hs) (bf t ht) (bg t ht) e.1 e.2
  have hv : ContinuousOn (fun s => V s s) (Icc 0 H) := by
    rw [Metric.continuousOn_iff]
    intro t ht a ha
    let η := a/(16*B+4)
    have hη : 0 < η := div_pos ha (by linarith)
    obtain ⟨ρ, hρ, hφ⟩ := moduli η hη
    obtain ⟨r', hr', h'⟩ := Metric.continuousAt_iff.mp (hV t ht).continuousAt (a/2) (half_pos ha)
    refine ⟨min ρ r', lt_min hρ hr', fun s hs hst => ?_⟩
    have hm := hmodV hs ht hη.le (hφ s hs t ht (lt_min_iff.mp hst).1)
    have hz := h' (lt_min_iff.mp hst).2
    have heq : η*(16*B+4) = a := div_mul_cancel₀ _ (by linarith)
    rw [Real.dist_eq] at hz ⊢
    exact (abs_sub_le _ (V s t) _).trans_lt (by nlinarith [mul_nonneg hB hη.le])
  exact hv

private theorem eventually_right_sum {H ε : ℝ} (hH : 0 ≤ H) (hε : 0 < ε)
    {v : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 H)) :
    ∀ᶠ n in atTop, ∀ t : ClockInterval H, |(∫ s in 0..(t:ℝ), v s) -
      (∑ k ∈ Finset.range (completed n t), v (((k:ℝ)+1)/population n))/population n| ≤ ε := by
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hv.abs
  let η := ε/(H+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hv) η hη
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [(Tendsto.const_div_atTop hN 1).eventually_lt_const hδ,
    (Tendsto.const_div_atTop hN C).eventually_lt_const hη] with n hn hc
  have hpos : 0 < population n := by unfold population; positivity
  let p (k : ℕ) := v (min (((k:ℝ)+1)/population n) H)
  have hmem (k : ℕ) : min (((k:ℝ)+1)/population n) H ∈ Icc 0 H :=
    ⟨le_min (by positivity) hH,min_le_right ..⟩
  have hp (k : ℕ) : |p k| ≤ C := hC (mem_image_of_mem _ (hmem k))
  have he (t : ClockInterval H) : |v t - p (completed n t)| ≤ η := by
    apply (hmod _ t.2 _ (hmem _) ?_).le
    have h₁ : (t:ℝ) ≤ ((completed n t:ℝ)+1)/population n :=
      (le_div_iff₀ hpos).mpr (by rw [mul_comm]; exact (Nat.lt_floor_add_one _).le)
    have h₂ : (completed n t:ℝ)/population n ≤ t :=
      (div_le_iff₀ hpos).mpr (by rw [mul_comm]; exact Nat.floor_le (mul_nonneg hpos.le t.2.1))
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_min h₁ t.2.2))]
    exact lt_of_le_of_lt (sub_le_iff_le_add'.mpr ((min_le_left _ _).trans
      (by rw [add_div]; exact add_le_add h₂ le_rfl))) hn
  intro t
  have hs : (∑ k ∈ Finset.range (completed n t), v (((k:ℝ)+1)/population n)) =
      ∑ k ∈ Finset.range (completed n t), p k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    unfold p
    rw [min_eq_left ((div_le_div_of_nonneg_right
      (show (k:ℝ)+1 ≤ completed n t by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk))
      hpos.le).trans (clock_floor_bounds n t).1.2)]
  rw [hs]
  exact (abs_integral_sub_completed_sum_le n p hp hη.le hv he t).trans
    (by linarith [show η*(H+1) = ε from div_mul_cancel₀ _ (by positivity)])

/-- Uniform completed-history bracket convergence for right-endpoint tests,
using the sum of absolute errors as a common bound for all prefixes. -/
theorem completedBorelTimeBirthBracketLLN_right_of_drift (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (f g : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    (hg : ∀ s ∈ Icc 0 H, Measurable (g s)) {B : ℝ}
    (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (bg : ∀ s ∈ Icc 0 H, ∀ x, |g s x| ≤ B)
    (uf : UniformTimeTest H f) (ug : UniformTimeTest H g) {ε : ℝ} (hε : 0 < ε) :
    let D := M.toSamplerData
    Tendsto (fun n => runLaw D n {ω | ∃ t : ClockInterval H, ε ≤
      |(∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) (f s) (g s)) -
        (∑ k ∈ Finset.range (completed n t), (runLaw D n)[birthInnovation D n k
          (f ((k+1 : ℕ) / population n)) * birthInnovation D n k (g ((k+1 : ℕ) / population n))
          | completedFiltration D n k] ω) / population n|}) atTop (𝓝 0) := by
  intro D
  let u : ClockInterval H := ⟨H,hH,le_rfl⟩
  let μ := runLaw D
  let T (n k : ℕ) := ((k:ℝ)+1)/population n
  let V s := testCov (fluidLiveMean M s) (f s) (g s)
  let Q n k := (μ n)[birthInnovation D n k (f (T n k)) * birthInnovation D n k (g (T n k))
    | completedFiltration D n k]
  let E n k ω := |Q n k ω - V (T n k)|
  let X n ω := (∑ k ∈ Finset.range (completed n u), E n k ω)/population n
  have hi n k : Integrable (E n k) (μ n) :=
    (integrable_condExp.sub (integrable_const _)).abs
  have hX : Tendsto (fun n => ∫ ω, X n ω ∂μ n) atTop (𝓝 0) := by
    simp only [X,integral_div,integral_finsetSum _ (fun k _ => hi _ k)]
    exact completed_event_covariance_L1_of_drift M hH f g hf hg bf bg uf ug u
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

end NestedSampling
