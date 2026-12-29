module

public import RefreshSourceBernstein
public import HistoricalHigherMoments

/-! # Discounted innovations with deterministic time-dependent tests

The G3.13 conditional Bernstein argument applies after each fresh deletion
order. The compensated process starts at one, allowing us to estimate the
initial cloud and the later innovations separately. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking.High
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

def compensated (n : ℕ) (f : ℕ → Point d → ℝ) (θ B : ℝ) (k : ℕ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  exp (∑ j ∈ Finset.range k, (θ * S.birthInnovation n j (f j) ω -
      bernsteinCoeff θ B * S.birthPredictableCov n j (f j) (f j) ω))

theorem compensated_supermartingale (n : ℕ)
    {f : ℕ → Point d → ℝ} (hf : ∀ i, Measurable (f i)) {B : ℝ} (hb : ∀ i z, |f i z| ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) (hsmall : θ*(2*B) < 1) :
    Supermartingale (compensated S n f θ B) (completedFiltration M.toSamplerData n) (runLaw M.toSamplerData n) := by
  let Z := compensated S n f θ B
  let μ := runLaw M.toSamplerData n
  let F := completedFiltration M.toSamplerData n
  let G := deletionSigma M.toSamplerData n
  let c := bernsteinCoeff θ B
  let I (j : ℕ) := S.birthInnovation n j (f j)
  let V (j : ℕ) := S.birthPredictableCov n j (f j) (f j)
  let A (j : ℕ) (ω : Noise M.toSamplerData n) := exp (θ * I j ω)
  let Q (j : ℕ) (ω : Noise M.toSamplerData n) := exp (-(c*V j ω))
  have hB₀ := (abs_nonneg _).trans (hb 0 0)
  have hbf (i) : ∃ C : ℝ, ∀ z, |f i z| ≤ C := ⟨B,hb i⟩
  have hbg (i z) : |(f i*f i) z| ≤ B^2 := by
    simp only [Pi.mul_apply, abs_mul, sq]
    exact mul_le_mul (hb i z) (hb i z) (abs_nonneg _) hB₀
  have hP (j : ℕ) := (S.borelBirthLaw n j (f j) (hf j) (hbf j)).1
  have hV (j : ℕ) : Measurable[G j] (V j) :=
    ((S.borelBirthLaw n j (f j*f j) ((hf j).mul (hf j)) ⟨_,hbg j⟩).1).sub ((hP j).mul (hP j))
  have hI (j : ℕ) : Measurable[F (j+1)] (I j) := S.measurable_birthInnovation_completed n j (f j) (hf j) (hbf j)
  have hA (j : ℕ) : Measurable[F (j+1)] (A j) := ((hI j).const_mul θ).exp
  have hQ (j : ℕ) : Measurable[G j] (Q j) := ((hV j).const_mul c).neg.exp
  have hsucc j : Z (j+1) = (Z j * Q j) * A j := by
    funext ω
    simp only [Z, compensated, Finset.sum_range_succ, Pi.mul_apply, A, Q, I, V, c,
      ← exp_add]
    congr 1
    ring
  have hz : Z 0 = fun _ => 1 := by funext ω; simp [Z,compensated]
  have hzm (j : ℕ) : Measurable[F j] (Z j) := by
    induction j with
    | zero =>
      rw [hz]
      exact measurable_const
    | succ j ih =>
      rw [hsucc]
      exact ((ih.mono (F.mono j.le_succ) le_rfl).mul
        ((hQ j).mono (deletionSigma_le_completed_succ M.toSamplerData n j) le_rfl)).mul (hA j)
  have hAb (j : ℕ) (ω : Noise M.toSamplerData n) : |A j ω| ≤ exp (θ*(2*B)) :=
    (abs_of_pos (exp_pos _)).le.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (S.abs_birthInnovation_le n j (f j) (hb j) ω)) hθ))
  have hQb (j : ℕ) (ω : Noise M.toSamplerData n) : |Q j ω| ≤ exp (|c| *(2*B^2)) := by
    have hp := S.abs_survivorRefreshMean_le (S.live n ω j) (ω.2 j).1 (hb j)
    have hp2 := S.abs_survivorRefreshMean_le (S.live n ω j) (ω.2 j).1 (hbg j)
    have hcov : |V j ω| ≤ 2*B^2 := by
      apply (abs_sub _ _).trans
      rw [abs_mul]
      nlinarith [mul_le_mul hp hp (abs_nonneg _) hB₀]
    unfold Q
    rw [abs_of_pos (exp_pos _), exp_le_exp]
    exact (neg_le_abs _).trans ((abs_mul ..).le.trans (mul_le_mul_of_nonneg_left hcov (abs_nonneg _)))
  have hiA (j) : Integrable (A j) μ := .of_bound ((hA j).mono (F.le _) le_rfl).aestronglyMeasurable
    _ (ae_of_all _ (hAb j))
  have hBoundQ (j) := ae_of_all μ (hQb j)
  have hQm (j) : AEStronglyMeasurable (Q j) μ := ((hQ j).mono ((deletionSigma_le_completed_succ M.toSamplerData n j).trans (F.le _)) le_rfl).aestronglyMeasurable
  have hzi (j : ℕ) : Integrable (Z j) μ := by
    induction j with
    | zero =>
      rw [hz]
      exact integrable_const _
    | succ j ih =>
      rw [hsucc]
      exact (ih.mul_bdd (hQm j) (hBoundQ j)).mul_bdd
        ((hA j).mono (F.le _) le_rfl).aestronglyMeasurable (ae_of_all _ (hAb j))
  apply supermartingale_nat (fun j => (hzm j).stronglyMeasurable) hzi
  intro j
  have hFG := completed_le_deletionSigma M.toSamplerData n j
  have hG := (deletionSigma_le_completed_succ M.toSamplerData n j).trans (F.le _)
  have hZQ : Measurable[G j] (Z j * Q j) := ((hzm j).mono hFG le_rfl).mul (hQ j)
  have hpull := condExp_mul_of_stronglyMeasurable_left hZQ.stronglyMeasurable
    ((hsucc j) ▸ (hzi (j+1))) (hiA j)
  have h : μ[Z (j+1) | G j] ≤ᵐ[μ] Z j := by
    rw [hsucc]
    filter_upwards [hpull, S.condExp_exp_birthInnovation_bernstein n j (hf j) (hb j) hθ hsmall]
      with ω he hm
    rw [he]
    change (Z j ω * Q j ω) * μ[A j | G j] ω ≤ _
    have hpos : 0 ≤ Z j ω * Q j ω := mul_nonneg (exp_pos _).le (exp_pos _).le
    apply (mul_le_mul_of_nonneg_left hm hpos).trans_eq
    change Z j ω * exp (-(c*V j ω)) * exp (c*V j ω) = _
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  refine (condExp_condExp_of_le hFG hG).symm.le.trans ?_
  rw [← condExp_of_stronglyMeasurable (F.le j) (hzm j).stronglyMeasurable (hzi j)]
  exact condExp_mono integrable_condExp (hzi j) h


/-- A countable crossing estimate, with no deterministic terminal event. -/
theorem compensated_crossing (n : ℕ)
    {f : ℕ → Point d → ℝ} (hf : ∀ i, Measurable (f i)) {B : ℝ} (hb : ∀ i z, |f i z| ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) (hsmall : θ*(2*B) < 1) (u : ℝ) :
    (runLaw M.toSamplerData n).real {ω | ∃ k, exp u ≤ compensated S n f θ B k ω} ≤ exp (-u) := by
  let Z := compensated S n f θ B
  let μ := runLaw M.toSamplerData n
  let A := fun b : ℕ => {ω | ∃ k ≤ b, exp u ≤ Z k ω}
  have hm : Monotone A := by
    rintro i j hij ω ⟨k,hk,h⟩
    exact ⟨k,hk.trans hij,h⟩
  have hlim : Tendsto (fun b => μ.real (A b)) atTop (𝓝 (μ.real (⋃ b, A b))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hm)
  have hA (b) : μ.real (A b) ≤ exp (-u) := by
    rw [exp_neg,← one_div,le_div_iff₀' (exp_pos _)]
    apply (nonnegative_supermartingale_crossing (compensated_supermartingale S n hf hb hθ hsmall)
      (fun _ _ => (exp_pos _).le) b (exp_pos u).le).trans
    simp [compensated]
  refine le_trans (measureReal_mono ?_) (le_of_tendsto' hlim hA)
  rintro ω ⟨k,h⟩
  exact mem_iUnion.mpr ⟨k,k,le_rfl,h⟩

end ParticleReview.Shrinking.High
