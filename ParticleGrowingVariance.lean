module

public import ParticleGrowingBinBound
public import ParticleGrowingSource

/-! # The G3.12 predictable variance budget on growing-batch scheduled rows -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem prediction_zero (k : Width n) (X : Label n → Point d) (o : OrderCode n) :
    prediction S k X o (fun _ => 0) = 0 :=
  abs_nonpos_iff.mp (abs_prediction_le S k X o (fun _ => (abs_zero (α := ℝ)).le))

/-- The covariance of a sum of K conditionally independent births
is charged K times against the same historical envelope. -/
theorem sourceVarianceProxy_le_record (k : Width n) (hk : fraction k ≤ 1/2) (J : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hJ : J ≤ ⌈H / fraction k⌉₊) {g : Point d → ℝ} (hg : Measurable g)
    {B : ℝ} (hb : ∀ z, |g z| ≤ B) (ω : Noise M k) :
    sourceVarianceProxy S k J g ω ≤ (∫ z, g z ^ 2 ∂M.prior) +
      (2*H+1) * recordMean S k ω J (refreshEnvelope S.moves (fun z => g z ^ 2)) := by
  let f (z : Point d) := g z ^ 2
  let E := refreshEnvelope S.moves f
  have hN : 0 < population n := by unfold population; positivity
  have hf : Measurable f := hg.pow_const 2
  have hfn : 0 ≤ f := fun z => sq_nonneg _
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have hfb (z) : |f z| ≤ B^2 := by
    simpa [f] using (sq_le_sq.mpr ((hb z).trans (le_abs_self B)))
  obtain ⟨_, hEn, _⟩ := refreshEnvelope_properties S.moves S.markov_moves hf hfn hfb
  have hrec := recordMean_nonneg S k ω J hEn
  have hratio := tilt_ratio_le_horizon k J hk hH hJ
  unfold sourceVarianceProxy
  apply add_le_add (ProbabilityTheory.variance_le_expectation_sq hg.aestronglyMeasurable) _
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ _j ∈ Finset.range J, (width k : ℝ) * (recordMean S k ω J E / (↑(n-k.val : ℕ)+1 : ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      let P := prediction S k (live S k ω j) (ω.2 j).1
      change (width k : ℝ) * (P (g*g) - P g * P g)/population n ≤ _
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (width k))
      calc
        _ ≤ P (g*g) / population n := div_le_div_of_nonneg_right (sub_le_self _ (mul_self_nonneg _)) hN.le
        _ = P f / population n := by congr 2; ext z; simp [f,sq]
        _ ≤ _ := (prediction_div_le_record S k j ω hf hfn hfb).trans
          (div_le_div_of_nonneg_right (monotone_recordMean S k ω hEn (Finset.mem_range.mp hj).le) (by positivity))
    _ = ((J:ℝ)/((↑(n-k.val : ℕ)+1 : ℝ)/width k))*recordMean S k ω J E := by simp [nsmul_eq_mul, div_div_eq_mul_div]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio hrec

/-- G3.12 for the actual row. The deterministic initial variance and the summed
deletion-conditional birth variances are bounded using a single historical record
tail. This statement uses no enlarged filtration on the initial sample. -/
theorem sourceVarianceProxy_exponential_tail (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (k : Width n) (hk : fraction k ≤ 1/2) (J : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hJ : J ≤ ⌈H / fraction k⌉₊) {g : Point d → ℝ} (hg : Measurable g)
    {B : ℝ} (hb : ∀ z, |g z| ≤ B) (x : ℝ) :
    let K := historyConcentrationConstant M H
    let D := 2*H+1
    let c := (2:ℝ)^M.T
    (runLaw M k).real {ω | (1+2*K*D*c)*(∫ z, g z ^ 2 ∂M.prior) +
      K*D*c*B^2*x/population n < sourceVarianceProxy S k J g ω} ≤ exp (-x) := by
  intro K D c
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  rcases hB₀.eq_or_lt with hB | hB
  · subst B
    have hz : g = fun _ => 0 := by
      funext z
      exact abs_nonpos_iff.mp (hb z)
    subst g
    have hzero : (fun _ : Point d => (0 : ℝ)) * (fun _ => 0) = (fun _ => 0) := by ext; simp
    simp [sourceVarianceProxy, birthPredictableCov, hzero, prediction_zero]
    rw [show ProbabilityTheory.variance (fun _ : Point d => 0) M.prior = 0 from ProbabilityTheory.variance_zero _]
    simp [le_of_lt (exp_pos _)]
  let f (z : Point d) := g z ^ 2
  let E := refreshEnvelope S.moves f
  let P := ∫ z, g z ^ 2 ∂M.prior
  have hf : Measurable f := hg.pow_const 2
  have hfn : 0 ≤ f := fun z => sq_nonneg _
  have hfb (z) : |f z| ≤ B^2 := by simpa [f] using (sq_le_sq.mpr ((hb z).trans (le_abs_self B)))
  obtain ⟨hEm,hEn,hEb⟩ := refreshEnvelope_properties S.moves S.markov_moves hf hfn hfb
  rw [S.length_moves] at hEb
  have hEπ : (∫ z, E z ∂M.prior) = c*P := by
    rw [integral_refreshEnvelope M S.moves S.markov_moves hInv hf hfn hfb, S.length_moves]
  have hD : 0 < D := by unfold D; positivity
  have hEB : 0 < c * B^2 := by unfold c; positivity
  have htail := recordMean_exponential_tail S hInv k J hH hk hJ hEm hEn hEB
    (fun z => (le_abs_self _).trans (hEb z)) x
  apply (measureReal_mono (μ := runLaw M k) (s₂ := {ω | 2*K*(∫ z, E z ∂M.prior) +
    K*(c*B^2)*x/population n < recordMean S k ω J E}) ?_).trans htail
  intro ω h
  change 2*K*(∫ z, E z ∂M.prior) + K*(c*B^2)*x/population n < recordMean S k ω J E
  rw [hEπ]
  have hV : sourceVarianceProxy S k J g ω ≤ P + D * recordMean S k ω J E :=
    sourceVarianceProxy_le_record S k hk J hH hJ hg hb ω
  change (1+2*K*D*c)*P + K*D*c*B^2*x/population n < sourceVarianceProxy S k J g ω at h
  apply (mul_lt_mul_iff_right₀ hD).mp
  have hscaled := h.trans_le hV
  ring_nf at hscaled ⊢
  linarith only [hscaled]

end ParticleReview.Growing
