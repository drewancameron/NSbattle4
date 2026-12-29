module

public import ParticleAdaptiveRank
public import ParticleAdaptiveSource
public import RefreshBackwardRegularity
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import BirthNoiseLimit
import FluidTrim
import FluidUniqueness
import ShellChartGluing
import Mathlib.MeasureTheory.Function.Floor

/-! # Centred historical record on adaptive rows (G2T.60–61)

The deletion-order predictor is evaluated on the actual survivors at each event.
The fractional last innovation vanishes at a grid point, including time zero. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
open scoped ENNReal
open NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

/-- G2T.60 assigns zero drift at a final grid point, where no cell remains. -/
def recordPredictiveDrift (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (s : ℝ) (f : Point d → ℝ) : ℝ :=
  if s = H ∧ population n * H = completed n H then 0
  else Real.sqrt (population n) * (S.predict n (completed n s) f ω - fluidLiveMean M s f)

/-- Exact martingale balance against the actual deletion-history survivor predictions. -/
theorem recordAt_sub_survivorIntegral (n : ℕ) (f : Point d → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (ω : Noise M.toSamplerData n) :
    S.recordAt n ω t f - S.recordAt n ω 0 f -
      (∫ s in (0:ℝ)..t, S.predict n (completed n s) f ω) = S.birthNoiseAt n f t ω := by
  let p j := S.predict n j f ω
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
    IntervalIntegrable (fun s => S.predict n (completed n s) f ω) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  let p (k : ℕ) := S.predict n k f ω
  have hm : Measurable (completed n) := (measurable_const.mul measurable_id).nat_floor
  exact Integrable.of_bound ((Measurable.of_discrete (f := p)).comp hm).aestronglyMeasurable C
    (ae_of_all _ fun _ => S.abs_predict_le n _ hb ω)

/-- Pathwise G2T.60 for every deterministic bounded Borel test, under the actual
initial cloud and conditional birth predictions through the observation time. -/
theorem centeredRecord_eq_initial_add_noise_add_drift {H t : ℝ}
    (ht : t ∈ Icc 0 H) (n : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    S.centeredRecord n ω t f = Real.sqrt (population n) *
      (S.liveMean n ω 0 f - ∫ x, f x ∂M.prior) +
      Real.sqrt (population n) * S.birthNoiseAt n f t ω +
      ∫ s in 0..t, S.recordPredictiveDrift H n ω s f := by
  let p (s : ℝ) := S.predict n (completed n s) f ω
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

theorem tendsto_centeredRecord_of_pointwise (n : ℕ)
    {ι : Type*} {G : ι → Point d → ℝ} (hG : ∀ i, Measurable (G i))
    {B : ℝ} (hb : ∀ i x, |G i x| ≤ B) {u : ℕ → ι} {z : ι}
    (hp : ∀ x, Tendsto (fun j => G (u j) x) atTop (𝓝 (G z x)))
    (ω : Noise M.toSamplerData n) {t : ℝ} (_ht : 0 ≤ t) :
    Tendsto (fun j => S.centeredRecord n ω t (G (u j))) atTop
      (𝓝 (S.centeredRecord n ω t (G z))) := by
  have hfluid : Tendsto (fun j => fluidRecordMean M t (G (u j))) atTop
      (𝓝 (fluidRecordMean M t (G z))) := by
    simp_rw [← integral_fluidRecordLaw]
    exact tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun j => (hG _).aestronglyMeasurable) (integrable_const _)
      (fun j => ae_of_all _ (hb (u j))) (ae_of_all _ hp)
  have hinit : Tendsto (fun j => S.liveMean n ω 0 (G (u j))) atTop (𝓝 (S.liveMean n ω 0 (G z))) :=
    (tendsto_finsetSum Finset.univ fun i _ => hp (ω.1 i)).div_const _
  have hrec : Tendsto (fun j => S.recordMean n ω (completed n t) (G (u j))) atTop
      (𝓝 (S.recordMean n ω (completed n t) (G z))) :=
    hinit.add ((tendsto_finsetSum _ fun i _ => hp (S.birth n ω (i+1))).div_const _)
  have hat : Tendsto (fun j => S.recordAt n ω t (G (u j))) atTop (𝓝 (S.recordAt n ω t (G z))) := by
    unfold recordAt
    dsimp only
    split_ifs
    · exact hrec
    · exact hrec.add (((hp _).const_mul _).div_const _)
  exact (hat.sub hfluid).const_mul _

end ParticleReview.AdaptiveRule
