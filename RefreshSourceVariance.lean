module

public import RefreshBinBound
public import RefreshInnovation

/-! # The G3.12 predictable variance budget on scheduled rows -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem survivorRefreshMean_zero {n : ℕ} (X : Label n → Point d) (o : OrderCode n) :
    survivorRefreshMean M S.moves X o (fun _ => 0) = 0 :=
  abs_nonpos_iff.mp (S.abs_survivorRefreshMean_le X o (fun _ => (abs_zero (α := ℝ)).le))

/-- The variance proxy in G3.12 for an initial empirical projection and its
completed innovations through event J. The initial term is the deterministic
prior variance. Each birth covariance conditions on its own deletion history. -/
def sourceVarianceProxy (n J : ℕ) (g : Point d → ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  ProbabilityTheory.variance g M.prior +
    (∑ j ∈ Finset.range J, S.birthPredictableCov n j g g ω) / population n

private theorem sourceVarianceProxy_le_record (n J : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hJ : J ≤ ⌈population n * H⌉₊) {g : Point d → ℝ} (hg : Measurable g)
    {B : ℝ} (hb : ∀ z, |g z| ≤ B) (ω : Noise M.toSamplerData n) :
    S.sourceVarianceProxy n J g ω ≤ (∫ z, g z ^ 2 ∂M.prior) +
      (2*H+1) * S.recordMean n ω J (refreshEnvelope S.moves (fun z => g z ^ 2)) := by
  let f (z : Point d) := g z ^ 2
  let E := refreshEnvelope S.moves f
  have hN : 0 < population n := by unfold population; positivity
  have hf : Measurable f := hg.pow_const 2
  have hfn : 0 ≤ f := fun z => sq_nonneg _
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have hfb (z) : |f z| ≤ B^2 := by
    simpa [f] using (sq_le_sq.mpr ((hb z).trans (le_abs_self B)))
  obtain ⟨_, hEn, _⟩ := refreshEnvelope_properties S.moves S.markov_moves hf hfn hfb
  have hrec := S.recordMean_nonneg n ω J hEn
  have hratio : (J : ℝ)/(n+1) ≤ 2*H+1 := by
    have hj := (Nat.cast_le (α := ℝ)).mpr hJ
    have hj' := hj.trans (Nat.ceil_lt_add_one (mul_nonneg hN.le hH)).le
    apply (div_le_iff₀ (by positivity : 0 < (n+1:ℝ))).mpr (hj'.trans ?_)
    unfold population
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hH, Nat.cast_nonneg (α := ℝ) n]
  unfold sourceVarianceProxy
  apply add_le_add (ProbabilityTheory.variance_le_expectation_sq hg.aestronglyMeasurable) _
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ _j ∈ Finset.range J, S.recordMean n ω J E / (n+1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      let P := survivorRefreshMean M S.moves (S.live n ω j) (ω.2 j).1
      change (P (g*g) - P g * P g)/population n ≤ _
      calc
        _ ≤ P (g*g) / population n := div_le_div_of_nonneg_right (sub_le_self _ (mul_self_nonneg _)) hN.le
        _ = P f / population n := by congr 2; ext z; simp [f,sq]
        _ ≤ _ := (S.survivorRefreshMean_div_le_record n j ω hf hfn hfb).trans
          (div_le_div_of_nonneg_right (S.monotone_recordMean n ω hEn (Finset.mem_range.mp hj).le) (by positivity))
    _ = ((J:ℝ)/(n+1))*S.recordMean n ω J E := by simp [nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio hrec

/-- G3.12 for the actual row. The deterministic initial variance and the summed
deletion-conditional birth variances are bounded using a single historical record
tail. This statement uses no enlarged filtration on the initial sample. -/
theorem sourceVarianceProxy_exponential_tail (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (n J : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hJ : J ≤ ⌈population n * H⌉₊) {g : Point d → ℝ} (hg : Measurable g)
    {B : ℝ} (hb : ∀ z, |g z| ≤ B) (x : ℝ) :
    let K := historyConcentrationConstant M H
    let D := 2*H+1
    let c := (2:ℝ)^M.T
    (runLaw M.toSamplerData n).real {ω | (1+2*K*D*c)*(∫ z, g z ^ 2 ∂M.prior) +
      K*D*c*B^2*x/population n < S.sourceVarianceProxy n J g ω} ≤ exp (-x) := by
  intro K D c
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  rcases hB₀.eq_or_lt with hB | hB
  · subst B
    have hz : g = fun _ => 0 := by
      funext z
      exact abs_nonpos_iff.mp (hb z)
    subst g
    have hzero : (fun _ : Point d => (0 : ℝ)) * (fun _ => 0) = (fun _ => 0) := by ext; simp
    simp [sourceVarianceProxy, birthPredictableCov, hzero, S.survivorRefreshMean_zero]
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
  have htail := S.recordMean_exponential_tail hInv n J hH hJ hEm hEn hEB
    (fun z => (le_abs_self _).trans (hEb z)) x
  apply (measureReal_mono (μ := runLaw M.toSamplerData n) (s₂ := {ω | 2*K*(∫ z, E z ∂M.prior) +
    K*(c*B^2)*x/population n < S.recordMean n ω J E}) ?_).trans htail
  intro ω h
  change 2*K*(∫ z, E z ∂M.prior) + K*(c*B^2)*x/population n < S.recordMean n ω J E
  rw [hEπ]
  have hV : S.sourceVarianceProxy n J g ω ≤ P + D * S.recordMean n ω J E :=
    S.sourceVarianceProxy_le_record n J hH hJ hg hb ω
  change (1+2*K*D*c)*P + K*D*c*B^2*x/population n < S.sourceVarianceProxy n J g ω at h
  apply (mul_lt_mul_iff_right₀ hD).mp
  have hscaled := h.trans_le hV
  ring_nf at hscaled ⊢
  linarith only [hscaled]

end NestedSampling.RefreshSchedule
