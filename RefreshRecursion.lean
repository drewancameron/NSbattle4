module

public import RefreshRank
public import RefreshInnovation
public import RefreshBackwardRegularity
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import BirthNoiseLimit
import FluidTrim
import ShellChartGluing
import Mathlib.MeasureTheory.Function.Floor

/-! # Centred historical record on ordered refreshment rows (G2T.60–61)

The deletion-order predictor is evaluated on the actual survivors at each event.
The fractional last innovation vanishes at a grid point, including time zero. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- Cumulative errors of the deletion-history predictions, before division by N. -/
def birthNoiseSum (n : ℕ) (f : Point d → ℝ) (k : ℕ)
    (ω : Noise M.toSamplerData n) : ℝ := ∑ j ∈ Finset.range k, S.birthInnovation n j f ω

/-- Interpolated innovations in record units, with the full N denominator. -/
def birthNoiseAt (n : ℕ) (f : Point d → ℝ) (t : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  (S.birthNoiseSum n f (completed n t) ω +
    (population n * t - completed n t) * S.birthInnovation n (completed n t) f ω) / population n

/-- Exact martingale balance against the actual deletion-history survivor predictions. -/
theorem recordAt_sub_survivorIntegral (n : ℕ) (f : Point d → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (ω : Noise M.toSamplerData n) :
    S.recordAt n ω t f - S.recordAt n ω 0 f -
      (∫ s in (0:ℝ)..t, survivorRefreshMean M S.moves (S.live n ω (completed n s))
        (ω.2 (completed n s)).1 f) = S.birthNoiseAt n f t ω := by
  let p j := survivorRefreshMean M S.moves (S.live n ω j) (ω.2 j).1 f
  rw [integral_completed_step n p ht]
  have hz : completed n 0 = 0 := by simp [completed]
  simp only [recordAt, hz, mul_zero, Nat.cast_zero, sub_zero, ite_true,
    recordMean, Finset.range_zero, Finset.sum_empty, zero_div, add_zero]
  simp only [birthNoiseAt, birthNoiseSum, birthInnovation, Finset.sum_sub_distrib, p]
  split_ifs with h
  · rw [h]
    ring
  · ring

private theorem intervalIntegrable_prediction (n : ℕ)
    (ω : Noise M.toSamplerData n) {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => survivorRefreshMean M S.moves
      (S.live n ω (completed n s)) (ω.2 (completed n s)).1 f) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  let p (k : ℕ) := survivorRefreshMean M S.moves (S.live n ω k) (ω.2 k).1 f
  have hm : Measurable (completed n) := (measurable_const.mul measurable_id).nat_floor
  exact Integrable.of_bound ((Measurable.of_discrete (f := p)).comp hm).aestronglyMeasurable C
    (ae_of_all _ fun _ => S.abs_survivorRefreshMean_le _ _ hb)

/-- Pathwise G2T.60 for every deterministic bounded Borel test, under the actual
initial cloud and conditional birth predictions through the observation time. -/
theorem centeredRecord_eq_initial_add_noise_add_drift {H t : ℝ}
    (ht : t ∈ Icc 0 H) (n : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    S.centeredRecord n ω t f = Real.sqrt (population n) *
      (S.liveMean n ω 0 f - ∫ x, f x ∂M.prior) +
      Real.sqrt (population n) * S.birthNoiseAt n f t ω +
      ∫ s in 0..t, S.recordPredictiveDrift H n ω s f := by
  let p (s : ℝ) := survivorRefreshMean M S.moves
    (S.live n ω (completed n s)) (ω.2 (completed n s)).1 f
  have hi := S.intervalIntegrable_prediction n ω hb ht.1
  have hμ : IntervalIntegrable (fun s => fluidLiveMean M s f) volume 0 t := by
    simpa only [fluidLiveMean_replacementTest M _ hf hb] using
      intervalIntegrable_fluidInflow M ht.1 hf hb
  have he : (Ioo 0 t).EqOn (fun s => S.recordPredictiveDrift H n ω s f)
      (fun s => Real.sqrt (population n) * (p s - fluidLiveMean M s f)) := by
    intro s hs
    simp [recordPredictiveDrift, (hs.2.trans_le ht.2).ne, p]
  have hrec := S.recordAt_sub_survivorIntegral n f ht.1 ω
  have hzero : S.recordAt n ω 0 f = S.liveMean n ω 0 f := by
    simp [recordAt, recordMean, completed]
  have hfluid := fluidRecordMean_eq_prior_add_inflow M ht.1 hf hb
  simp only [fluidLiveMean_replacementTest M _ hf hb] at hfluid
  rw [centeredRecord, hfluid, intervalIntegral.integral_congr_Ioo_of_le ht.1 he,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi hμ, ← hrec, hzero]
  ring

/-- The fractional last cell is the only difference between the two scaled
innovation sums. At an exact grid point the coefficient is zero. -/
theorem scaled_birthNoiseAt_sub_completed (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (f : Point d → ℝ) :
    Real.sqrt (population n) * S.birthNoiseAt n f t ω -
      S.birthNoiseSum n f (completed n t) ω / Real.sqrt (population n) =
    (population n * t - completed n t) * S.birthInnovation n (completed n t) f ω /
      Real.sqrt (population n) := by
  let N := population n
  let θ := N * t - completed n t
  have hN : 0 < N := by dsimp [N, population]; positivity
  have hroot := Real.sqrt_pos.mpr hN
  have hsq := Real.sq_sqrt hN.le
  change Real.sqrt N * ((S.birthNoiseSum n f (completed n t) ω +
    θ * S.birthInnovation n (completed n t) f ω) / N) - _ / Real.sqrt N =
    θ * S.birthInnovation n (completed n t) f ω / Real.sqrt N
  field_simp [hN.ne', hroot.ne']
  rw [hsq]
  ring

/-- Uniform pathwise grid error between the interpolated birth noise and the
completed-event noise in the scaling of the CLT. -/
theorem abs_scaled_birthNoiseAt_sub_completed_le (n : ℕ)
    (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ} {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) :
    |Real.sqrt (population n) * S.birthNoiseAt n f t ω -
      S.birthNoiseSum n f (completed n t) ω / Real.sqrt (population n)| ≤
      2 * C / Real.sqrt (population n) := by
  let N := population n
  have hN : 0 < N := by dsimp [N, population]; positivity
  have hroot := Real.sqrt_pos.mpr hN
  let θ := N * t - completed n t
  have hθ : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le ht))
  have hθ1 : θ ≤ 1 := by
    dsimp [θ, completed, N]
    linarith only [Nat.lt_floor_add_one (population n * t)]
  rw [S.scaled_birthNoiseAt_sub_completed, abs_div, abs_of_pos hroot, abs_mul, abs_of_nonneg hθ]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hθ1 (abs_nonneg _)).trans
    (by simpa using S.abs_birthInnovation_le n (completed n t) f hb ω)) hroot.le

/-- Joint Borel evaluation of the centred record. Evaluation times, bounded
test families and physical runs can share an arbitrary Borel parameter. -/
theorem measurable_centeredRecord_param {A : Type*} [MeasurableSpace A]
    (n : ℕ) {ω : A → Noise M.toSamplerData n} (hω : Measurable ω)
    {t : A → ℝ} (ht : Measurable t) {f : A → Point d → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable fun a => S.centeredRecord n (ω a) (t a) (f a) := by
  let k (a : A) := completed n (t a)
  let θ (a : A) := population n * t a - k a
  have hk : Measurable k := (measurable_const.mul ht).nat_floor
  have hθ : Measurable θ := (measurable_const.mul ht).sub ((measurable_of_countable
    (fun j : ℕ => (j : ℝ))).comp hk)
  have hi (i : Label n) : Measurable (fun a => f a ((ω a).1 i)) :=
    hf.comp (measurable_id.prodMk (((measurable_pi_apply i).comp measurable_fst).comp hω))
  have hb (j : ℕ) : Measurable (fun a => f a (S.birth n (ω a) (j+1))) :=
    hf.comp (measurable_id.prodMk ((S.measurable_birth n (j+1)).comp hω))
  have hbirth : Measurable (fun a => f a (S.birth n (ω a) (k a + 1))) :=
    (measurable_from_prod_countable_left (f := fun p : A × ℕ =>
      f p.1 (S.birth n (ω p.1) (p.2+1))) hb).comp (measurable_id.prodMk hk)
  have hsum : Measurable (fun a => ∑ j ∈ Finset.range (k a),
      f a (S.birth n (ω a) (j+1))) :=
    (measurable_from_prod_countable_left (f := fun p : A × ℕ =>
      ∑ j ∈ Finset.range p.2, f p.1 (S.birth n (ω p.1) (j+1)))
      (fun k => Finset.measurable_sum (Finset.range k) (fun j _ => hb j))).comp (measurable_id.prodMk hk)
  have hrec : Measurable (fun a => S.recordMean n (ω a) (k a) (f a)) :=
    ((Finset.measurable_sum _ (fun i _ => hi i)).div_const _).add (hsum.div_const _)
  have hat : Measurable (fun a => S.recordAt n (ω a) (t a) (f a)) :=
    Measurable.ite (measurableSet_eq_fun hθ measurable_const) hrec
      (hrec.add ((hθ.mul hbirth).div_const _))
  have hmass : Measurable (fun p : A × Point d => M.mass p.2) := M.measurable_mass.comp measurable_snd
  have hexp : Measurable (fun p : A × Point d => Real.exp (t p.1)) :=
    (Real.measurable_exp.comp ht).comp measurable_fst
  have hweight : Measurable (fun p : A × Point d => if 0 < M.mass p.2 then
      min (Real.exp (t p.1)) (M.mass p.2)⁻¹ else Real.exp (t p.1)) := Measurable.ite (measurableSet_lt measurable_const hmass)
    (hexp.min hmass.inv) hexp
  have hfluid : Measurable (fun a => fluidRecordMean M (t a) (f a)) :=
    ((hweight.mul hf).stronglyMeasurable.integral_prod_right' (ν := M.prior)).measurable
  exact (hat.sub hfluid).const_mul _

/-- The generator evaluated on the physical record at the same time is
integrable through each deterministic terminal time on every run. -/
theorem intervalIntegrable_centeredRecord_generator (n : ℕ)
    (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    IntervalIntegrable (fun s => S.centeredRecord n ω s (refreshBackwardGenerator M S.moves s f))
      volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
  let U := Ioo (0:ℝ) t
  obtain ⟨m,hm⟩ := M.minimum_zero
  have hA : Measurable (fun p : U × Point d => refreshBackwardGenerator M S.moves p.1 f p.2) := by
    exact measurable_refreshOrderedResponse_param M S.moves S.markov_moves (k := 1)
      (u := fun (s : U) (_ : Fin 1) => (s:ℝ)) (fun _ => measurable_subtype_coe)
      (fun s _ => s.2.1) (f := fun _ => f) (hf.comp measurable_snd)
  have hmXi := S.measurable_centeredRecord_param n (ω := fun _ : U => ω)
    measurable_const measurable_subtype_coe (f := fun s => refreshBackwardGenerator M S.moves s f) hA
  refine Integrable.of_bound
    (aemeasurable_restrict_of_measurable_subtype measurableSet_Ioo hmXi).aestronglyMeasurable
    (2 * Real.sqrt (population n) * (1+t) * (2*C)) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
  have hr : r s ∈ Ioo (0:ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs.1)⟩
  have hA' : Measurable (refreshBackwardGenerator M S.moves s f) := hA.comp (measurable_const (a := (⟨s,hs⟩ : U)) |>.prodMk measurable_id)
  refine (S.abs_centeredRecord_le n ω hs.1.le hA' (C := 2*C)
    (abs_refreshBackwardGenerator_le M S.moves S.markov_moves s hb
      (abs_tau_le_of_unit M ((M.tau_eq_massAngularTrace hm ⟨r s,hr⟩ _).trans (M.massAngularTrace_one hm _)) hb))).trans ?_
  have hC := (abs_nonneg _).trans (hb 0)
  gcongr
  exact hs.2.le

/-- The nonlinear comparison residual of G2T.54 uses completed innovations. -/
def recordComparisonResidual (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (f : Point d → ℝ) : ℝ :=
  S.centeredRecord n ω t f - Real.sqrt (population n) *
    (S.liveMean n ω 0 f - ∫ x, f x ∂M.prior) -
    S.birthNoiseSum n f (completed n t) ω / Real.sqrt (population n) -
    ∫ s in 0..t, S.centeredRecord n ω s (refreshBackwardGenerator M S.moves s f)

/-- The integrated drift residual in G2T.61. -/
def integratedRecordResidual (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (f : Point d → ℝ) : ℝ :=
  ∫ s in 0..t, S.recordPredictiveDrift H n ω s f -
    S.centeredRecord n ω s (refreshBackwardGenerator M S.moves s f)

theorem intervalIntegrable_recordPredictiveDrift (n : ℕ)
    (ω : Noise M.toSamplerData n) {H t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    IntervalIntegrable (fun s => S.recordPredictiveDrift H n ω s f) volume 0 t := by
  have hi := S.intervalIntegrable_prediction n ω hb ht.1
  have hμ : IntervalIntegrable (fun s => fluidLiveMean M s f) volume 0 t := by
    simpa only [fluidLiveMean_replacementTest M _ hf hb] using
      intervalIntegrable_fluidInflow M ht.1 hf hb
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp
    ((hi.sub hμ).const_mul (Real.sqrt (population n)))).congr_fun ?_ measurableSet_Ioo
  intro s hs
  simp [recordPredictiveDrift, (hs.2.trans_le ht.2).ne]

/-- Exact comparison of the two residuals with the last partially observed event. -/
theorem recordComparisonResidual_sub_integrated (n : ℕ)
    (ω : Noise M.toSamplerData n) {H t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    S.recordComparisonResidual n ω t f - S.integratedRecordResidual H n ω t f =
      Real.sqrt (population n) * S.birthNoiseAt n f t ω -
        S.birthNoiseSum n f (completed n t) ω / Real.sqrt (population n) := by
  rw [recordComparisonResidual, integratedRecordResidual,
    S.centeredRecord_eq_initial_add_noise_add_drift ht n ω hf hb,
    intervalIntegral.integral_sub (S.intervalIntegrable_recordPredictiveDrift n ω ht hf hb)
      (S.intervalIntegrable_centeredRecord_generator n ω ht.1 hf hb)]
  ring

/-- G2T.61 uniformly in observation time and path, for every bounded Borel test. -/
theorem abs_recordComparisonResidual_sub_integrated_le (n : ℕ)
    (ω : Noise M.toSamplerData n) {H t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |S.recordComparisonResidual n ω t f - S.integratedRecordResidual H n ω t f| ≤
      2*C/Real.sqrt (population n) := by
  rw [S.recordComparisonResidual_sub_integrated n ω ht hf hb]
  exact S.abs_scaled_birthNoiseAt_sub_completed_le n ω ht.1 hb

/-- Joint Borel evaluation of an innovation when the event, physical test and
run are all selected by the same Borel parameter. -/
theorem measurable_birthInnovation_param {A : Type*} [MeasurableSpace A]
    (n : ℕ) {ω : A → Noise M.toSamplerData n} (hω : Measurable ω)
    {k : A → ℕ} (hk : Measurable k) {f : A → Point d → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun a => S.birthInnovation n (k a) (f a) (ω a)) := by
  refine (measurable_from_prod_countable_left (f := fun p : A × ℕ =>
    S.birthInnovation n p.2 (f p.1) (ω p.1)) ?_).comp (measurable_id.prodMk hk)
  intro j
  exact (hf.comp (measurable_id.prodMk ((S.measurable_birth n (j+1)).comp hω))).sub
    (measurable_survivorRefreshMean_param M S.moves S.markov_moves ((S.measurable_live n j).comp hω)
      (((measurable_pi_apply j).comp hω.snd).fst) hf)

/-- At any fixed positive depth, the integral of the actual row L² norm of the
fractional-cell residual is bounded by the simplex volume times the grid error. -/
theorem integrated_ordered_recordResidual_grid_le (n k : ℕ) {H t : ℝ}
    (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) :
    let δ (u : Fin (k+1) → ℝ) (ω : Noise M.toSamplerData n) :=
      S.recordComparisonResidual n ω (u 0) (refreshOrderedResponse M S.moves u f) -
        S.integratedRecordResidual H n ω (u 0) (refreshOrderedResponse M S.moves u f)
    let err u := lpNorm (δ u) 2 (runLaw M.toSamplerData n)
    IntegrableOn err (timeSimplex (k+1) 0 t) ∧
    (∫ u in timeSimplex (k+1) 0 t, err u) ≤
      (2 * (2^(k+1) * C) / Real.sqrt (population n)) * (t^(k+1) / (k+1).factorial) := by
  intro δ err
  let U := timeSimplex (k+1) 0 t
  let D := M.toSamplerData
  let Ω := Noise M.toSamplerData n
  let q (u : U) := u.val 0
  let F (u : U) := refreshOrderedResponse M S.moves u.val f
  have hq : Measurable q := (measurable_pi_apply 0).comp measurable_subtype_coe
  have hF : Measurable (Function.uncurry F) := measurable_refreshOrderedResponse_param M S.moves S.markov_moves
    (u := fun u : U => u.val) (fun i => (measurable_pi_apply i).comp measurable_subtype_coe)
    (fun u i => (u.2.2 i).1) (f := fun _ => f) (hf.comp measurable_snd)
  have hB (u : U) : ∀ x, |F u x| ≤ 2^(k+1) * C :=
    abs_refreshOrderedResponse_le M S.moves S.markov_moves le_rfl u.2 hb
  have htime (u : U) : q u ∈ Icc 0 H := ⟨(u.2.2 0).1.le, (u.2.2 0).2.le.trans ht.2⟩
  have hdiff : Measurable (fun p : U × Ω => δ p.1.val p.2) := by
    have htime' : Measurable (fun p : U × Ω => q p.1) := hq.comp measurable_fst
    have hk : Measurable (fun p : U × Ω => completed n (q p.1)) := (measurable_const.mul htime').nat_floor
    have hθ := ((measurable_const (a := population n)).mul htime').sub ((measurable_of_countable (fun j : ℕ => (j : ℝ))).comp hk)
    have hη := S.measurable_birthInnovation_param n measurable_snd hk
      (f := fun p : U × Ω => F p.1)
      (hF.comp (measurable_fst.fst.prodMk measurable_snd))
    convert (hθ.mul hη).div_const (Real.sqrt (population n)) using 1
    funext p
    exact (S.recordComparisonResidual_sub_integrated n p.2 (htime p.1)
      hF.of_uncurry_left (hB p.1)).trans (S.scaled_birthNoiseAt_sub_completed n p.2 _ _)
  have herr : Measurable (fun u : U => err u.val) := by
    let g (p : U × Ω) := δ p.1.val p.2
    have hpow : Measurable (fun p : U × Ω => ‖g p‖ ^ (2 : ℝ≥0∞).toReal) := hdiff.norm.pow_const _
    have hin := hpow.stronglyMeasurable.integral_prod_right' (ν := runLaw D n)
    convert hin.measurable.pow_const ((2 : ℝ≥0∞).toReal)⁻¹ using 1
    funext u
    exact lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      ((hdiff.comp (measurable_const (a := u) |>.prodMk measurable_id)).aestronglyMeasurable)
  let B := 2 * (2^(k+1) * C) / Real.sqrt (population n)
  have hC := (abs_nonneg _).trans (hb 0)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hbound (u : U) : ‖err u.val‖ ≤ B := by
    change |lpNorm _ 2 _| ≤ B
    rw [abs_of_nonneg lpNorm_nonneg]
    refine (lpNorm_mono_real (memLp_const (μ := runLaw D n) B) (fun ω =>
      S.abs_recordComparisonResidual_sub_integrated_le n ω (htime u) hF.of_uncurry_left (hB u))).trans_eq ?_
    simp [Real.norm_eq_abs, abs_of_nonneg hB0]
  have hU := measurableSet_timeSimplex (k+1) 0 t
  have hfin := timeSimplex_volume_lt_top (k+1) 0 t
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hfin.ne
  constructor
  · exact Integrable.of_bound (aemeasurable_restrict_of_measurable_subtype hU herr).aestronglyMeasurable
      B ((ae_restrict_mem hU).mono fun u hu => hbound ⟨u,hu⟩)
  · refine (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const hfin
      (f := err) (C := B) (fun u hu => hbound ⟨u,hu⟩)).trans ?_)
    exact mul_le_mul_of_nonneg_left (by simpa using timeSimplex_real_volume_le (k+1) ht.1) hB0

end NestedSampling.RefreshSchedule
