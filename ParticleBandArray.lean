module

public import ParticleBandArrayRow
public import InitialBirthCLT
import all InitialBirthCLT
import ParticleLateCriticalRegion
import ParticleLateUniform
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # A triangular central limit theorem for rare strict ranks

At deterministic integer horizons the proxy birth probability is the
prior mass divided by the current assigned weight. The prediction
error is summed in mean absolute value relative to the expected
initial count. No lower polynomial growth rate is required.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private theorem array_exponent (n K : ℕ) {a : ℝ} (ha : 0 < a) (u c : ℝ) (w : ℕ → ℝ) :
    let R := sqrt (population n * a)
    population n * (-((u * c / R)^2/2)*a) +
      (∑ i ∈ Finset.range K, -((u * w i / R)^2/2)*(a / remainingWeight n i)) =
      -(u^2/2)*(c^2 + (∑ i ∈ Finset.range K, (w i)^2 / remainingWeight n i) / population n) := by
  intro R
  have hN : 0 < population n := by unfold population; positivity
  have hR : R^2 = population n * a := sq_sqrt (by positivity)
  rw [mul_add (-(u^2/2)),Finset.sum_div,Finset.mul_sum]
  congr 1
  · rw [div_pow,hR]
    field_simp
  apply Finset.sum_congr rfl
  intro i _
  have hi : 0 < remainingWeight n i := exp_pos _
  rw [div_pow,hR]
  field_simp

private theorem array_bound (n J : ℕ) {a : ℝ} (ha : 0 < a)
    (c u C : ℝ) (w : ℕ → ℝ)
    (hc : |c| ≤ C) (hw : ∀ i < completed n J, |w i| ≤ C)
    (hs : |u| * C / sqrt (population n * a) ≤ 1/2)
    (hB : a / r J ≤ 1) :
    let S := RefreshSchedule.gaussian M
    let f := rankMark M a
    let μ := runLaw M.toSamplerData n
    let X := fun ω : Noise M.toSamplerData n =>
      (c * (∑ j : Label n, (f (ω.1 j) - a)) +
        ∑ i ∈ Finset.range (completed n J), w i * S.birthInnovation n i f ω) / sqrt (population n * a)
    let v := c^2 + (∑ i ∈ Finset.range (completed n J), (w i)^2 / remainingWeight n i) / population n
    ‖(∫ ω, Complex.exp ((u * X ω : ℝ) * Complex.I) ∂μ) - (exp (-(u^2/2)*v) : ℂ)‖ ≤
      10*(|u| * C)^2 * (((∑ i ∈ Finset.range (completed n J), ∫ ω, |survivorRefreshMean M S.moves
        (S.live n ω i) (ω.2 i).1 f - a / remainingWeight n i| ∂μ) / (population n * a)) +
        (1 + J) * (|u| * C / sqrt (population n * a) + a / r J) / r J) := by
  intro S f μ X v
  let R := sqrt (population n * a)
  let K := completed n J
  have hN : 0 < population n := by unfold population; positivity
  have hr : 0 < r J := exp_pos _
  have hK : (K : ℝ) = population n * J := by
    unfold K completed
    rw [show population n * J = (↑((n+2)*J : ℕ) : ℝ) by simp [population],Nat.floor_natCast]
  have h0 : a ≤ a / r J := le_div_iff₀ hr |>.mpr
    (mul_le_of_le_one_right ha.le (exp_le_one_iff.mpr (by simp)))
  have hb (i) : 0 ≤ a / remainingWeight n i := div_nonneg ha.le (exp_nonneg _)
  have hb' (i) (hi : i < K) : a / remainingWeight n i ≤ a / r J := by
    apply div_le_div_of_nonneg_left ha.le hr
    exact (remainingWeight_integer n J).symm.le.trans (Small.weight_anti n hi.le)
  have hs' (t) (ht : |t| ≤ C) : |u * t / R| ≤ |u| * C / R := by
    rw [abs_div,abs_mul,abs_of_nonneg (show 0 ≤ R from sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (abs_nonneg _)) (sqrt_nonneg _)
  have h := band_array_row S n K ha.le h0 hB (hs' c hc) hs hb hb'
    (w := fun i => u * w i / R) (fun i hi => hs' _ (hw i hi))
  have he (ω : Noise M.toSamplerData n) : u * X ω =
      u * c / R * (∑ j : Label n, (f (ω.1 j) - a)) +
      ∑ i ∈ Finset.range K, u * w i / R * S.birthInnovation n i f ω := by
    unfold X
    rw [← mul_div_assoc,mul_add,add_div]
    congr 1
    · unfold R; ring
    rw [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold R
    ring
  simp_rw [he]
  unfold v
  rw [← array_exponent n K ha u c w]
  refine h.trans_eq ?_
  rw [hK,div_pow,sq_sqrt (by positivity : 0 ≤ population n * a)]
  unfold R K f μ
  field_simp

/-- Weighted initial and birth fluctuations for a strict cut whose mass
tends to zero but whose expected initial count tends to infinity.
The fresh-order predictions need only approximate the deterministic
proxies in summed L¹ error, after division by the expected count. -/
theorem band_array_clt (J : ℕ) {a c : ℕ → ℝ} {w : ℕ → ℕ → ℝ} {V C : ℝ}
    (ha : Tendsto a atTop (𝓝 0))
    (hna : Tendsto (fun n => population n * a n) atTop atTop)
    (hb : ∀ᶠ n in atTop, |c n| ≤ C ∧ ∀ i < completed n J, |w n i| ≤ C)
    (hp : Tendsto (fun n =>
      let S := RefreshSchedule.gaussian M
      (∑ i ∈ Finset.range (completed n J), ∫ ω, |survivorRefreshMean M S.moves
        (S.live n ω i) (ω.2 i).1 (rankMark M (a n)) - a n / remainingWeight n i|
          ∂runLaw M.toSamplerData n) / (population n * a n)) atTop (𝓝 0))
    (hv : Tendsto (fun n => (c n)^2 +
      (∑ i ∈ Finset.range (completed n J), (w n i)^2 / remainingWeight n i) / population n)
        atTop (𝓝 V)) :
    TendstoInDistribution (fun n (ω : Noise M.toSamplerData n) =>
      (c n * (∑ j : Label n, (rankMark M (a n) (ω.1 j) - a n)) +
        ∑ i ∈ Finset.range (completed n J), w n i *
          (RefreshSchedule.gaussian M).birthInnovation n i (rankMark M (a n)) ω) /
      sqrt (population n * a n)) atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) := by
  let S := RefreshSchedule.gaussian M
  let μ := runLaw M.toSamplerData
  let X (n : ℕ) (ω : Noise M.toSamplerData n) :=
    (c n * (∑ j : Label n, (rankMark M (a n) (ω.1 j) - a n)) +
      ∑ i ∈ Finset.range (completed n J), w n i * S.birthInnovation n i (rankMark M (a n)) ω) /
        sqrt (population n * a n)
  let v n := (c n)^2 + (∑ i ∈ Finset.range (completed n J),
    (w n i)^2 / remainingWeight n i) / population n
  have hV : 0 ≤ V := by
    apply ge_of_tendsto' hv
    intro n
    exact add_nonneg (sq_nonneg _) (div_nonneg (Finset.sum_nonneg fun i _ =>
      div_nonneg (sq_nonneg _) (exp_nonneg _)) (by unfold population; positivity))
  have hm (n) : Measurable (X n) := by
    have hf := rankMark_measurable M (a n)
    have hi (i) := (S.measurable_birthInnovation_completed n i _ hf
      ⟨1,rankMark_bound M (a n)⟩).mono ((completedFiltration M.toSamplerData n).le _) le_rfl
    exact Measurable.div_const (Measurable.add
      ((Finset.measurable_fun_sum _ fun j _ =>
        (hf.comp ((measurable_pi_apply j).comp measurable_fst)).sub_const _).const_mul _)
      (Finset.measurable_fun_sum _ fun i _ => (hi i).const_mul _)) _
  apply TendstoInDistribution.of_tendsto_charFun (fun n => (hm n).aemeasurable) aemeasurable_id
  intro u
  rw [Measure.map_id,charFun_centered _ hV u]
  have hg : Tendsto (fun n => (exp (-(u^2/2)*v n) : ℂ)) atTop (𝓝 (exp (-(u^2/2)*V) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (continuous_exp.continuousAt.tendsto.comp (hv.const_mul _))
  have hs : Tendsto (fun n => |u| * C / sqrt (population n * a n)) atTop (𝓝 0) :=
    (tendsto_sqrt_atTop.comp hna).const_div_atTop _
  have hB : Tendsto (fun n => a n / r J) atTop (𝓝 0) := by
    simpa using ha.div_const (r J)
  have hlim := (hp.add (((hs.add hB).const_mul (1 + (J : ℝ))).div_const (r J))).const_mul
    (10*(|u| * C)^2)
  simp only [zero_add,mul_zero,zero_div] at hlim
  have hdiff : Tendsto (fun n => charFun ((μ n).map (X n)) u - (exp (-(u^2/2)*v n) : ℂ))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [hb,hna.eventually_gt_atTop 0,hs.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
      hB.eventually_le_const zero_lt_one] with n hn hn' hs' hB'
    have hpos : 0 < a n := pos_of_mul_pos_right hn' (by unfold population; positivity)
    rw [charFun_row (hm n).aemeasurable]
    exact array_bound M n J hpos (c n) u C (w n) hn.1 hn.2 hs' hB'
  simpa only [sub_add_cancel,zero_add] using hdiff.add hg

end ParticleReview.Shrinking
