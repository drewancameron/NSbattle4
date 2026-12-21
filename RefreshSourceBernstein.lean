module

public import RefreshInnovation
public import SourceBernstein

/-! # Exponential supermartingale on scheduled rows (G3.13) -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- Before the scheduled survivor seed and attempt draws of event k+1, the conditional
variance in the Bernstein estimate is exactly the survivor mixture covariance. -/
theorem condExp_exp_birthInnovation_bernstein (n k : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) (hsmall : θ*(2*B) < 1) :
    let μ := runLaw M.toSamplerData n
    let F := deletionSigma M.toSamplerData n k
    μ[fun ω => exp (θ * S.birthInnovation n k f ω) | F] ≤ᵐ[μ]
      fun ω => exp (θ^2 / (2*(1-θ*(2*B))) * S.birthPredictableCov n k f f ω) := by
  dsimp only
  have hF := (deletionSigma_le_completed_succ M.toSamplerData n k).trans ((completedFiltration M.toSamplerData n).le _)
  have h := condExp_exp_bernstein hF ((S.measurable_birthInnovation_completed n k f hf ⟨B,hb⟩).mono
    ((completedFiltration M.toSamplerData n).le _) le_rfl) (S.abs_birthInnovation_le n k f hb)
    (S.condExp_birthInnovation_deletion n k f hf ⟨B,hb⟩) hθ hsmall
  have hsq := S.condExp_birthInnovation_mul n k f f hf hf ⟨B,hb⟩ ⟨B,hb⟩
  have he : (fun ω => S.birthInnovation n k f ω ^ 2) = S.birthInnovation n k f * S.birthInnovation n k f := by
    ext ω
    simp [sq]
  filter_upwards [h, hsq] with ω hi hv
  change _ ≤ exp (_ * (runLaw M.toSamplerData n)[fun z => S.birthInnovation n k f z ^ 2 | deletionSigma M.toSamplerData n k] ω) at hi
  rwa [he,hv] at hi

/-- The initial factor and all subsequent factors are accumulated on the same
row. The first sum uses the original N iid samples, before any replacement. -/
def sourceBernsteinProcess (n : ℕ) (f : Point d → ℝ)
    (θ B : ℝ) (k : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  exp ((∑ i : Label n, (θ * (f (ω.1 i) - ∫ z, f z ∂M.prior) -
    bernsteinCoeff θ B * variance f M.prior)) +
    ∑ j ∈ Finset.range k, (θ * S.birthInnovation n j f ω -
      bernsteinCoeff θ B * S.birthPredictableCov n j f f ω))

/-- The actual iid cloud pays the initial variance term in the same exponential
supermartingale that will cover the completed births. -/
theorem integral_sourceBernsteinProcess_zero (n : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) (hsmall : θ*(2*B) < 1) :
    (∫ ω, S.sourceBernsteinProcess n f θ B 0 ω ∂runLaw M.toSamplerData n) ≤ 1 := by
  simpa only [sourceBernsteinProcess, NestedSampling.sourceBernsteinProcess,
    Finset.range_zero, Finset.sum_empty] using
    NestedSampling.integral_sourceBernsteinProcess_zero M.toSamplerData n hf hb hθ hsmall

/-- The initial cloud and the compensated birth exponentials form a nonnegative
supermartingale in the completed-event filtration. The one-step bound first
conditions on the freshly revealed deletion order. -/
theorem sourceBernsteinProcess_supermartingale (n : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) (hsmall : θ*(2*B) < 1) :
    Supermartingale (S.sourceBernsteinProcess n f θ B) (completedFiltration M.toSamplerData n) (runLaw M.toSamplerData n) := by
  let Z := S.sourceBernsteinProcess n f θ B
  let μ := runLaw M.toSamplerData n
  let F := completedFiltration M.toSamplerData n
  let G := deletionSigma M.toSamplerData n
  let c := bernsteinCoeff θ B
  let I (j : ℕ) := S.birthInnovation n j f
  let V (j : ℕ) := S.birthPredictableCov n j f f
  let A (j : ℕ) (ω : Noise M.toSamplerData n) := exp (θ * I j ω)
  let Q (j : ℕ) (ω : Noise M.toSamplerData n) := exp (-(c*V j ω))
  let σ := variance f M.prior
  have hB₀ := (abs_nonneg _).trans (hb 0)
  have hbf : ∃ C : ℝ, ∀ z, |f z| ≤ C := ⟨B,hb⟩
  have hbg (z) : |(f*f) z| ≤ B^2 := by
    simp only [Pi.mul_apply, abs_mul, sq]
    exact mul_le_mul (hb z) (hb z) (abs_nonneg _) hB₀
  have hP (j : ℕ) := (S.borelBirthLaw n j f hf hbf).1
  have hV (j : ℕ) : Measurable[G j] (V j) :=
    ((S.borelBirthLaw n j (f*f) (hf.mul hf) ⟨_,hbg⟩).1).sub ((hP j).mul (hP j))
  have hI (j : ℕ) : Measurable[F (j+1)] (I j) := S.measurable_birthInnovation_completed n j f hf hbf
  have hA (j : ℕ) : Measurable[F (j+1)] (A j) := ((hI j).const_mul θ).exp
  have hQ (j : ℕ) : Measurable[G j] (Q j) := ((hV j).const_mul c).neg.exp
  have hsucc j : Z (j+1) = (Z j * Q j) * A j := by
    funext ω
    simp only [Z, sourceBernsteinProcess, Finset.sum_range_succ, Pi.mul_apply, A, Q, I, V, c,
      ← exp_add]
    congr 1
    ring
  have hzm (j : ℕ) : Measurable[F j] (Z j) := by
    induction j with
    | zero =>
      unfold Z sourceBernsteinProcess
      apply Measurable.exp
      have hinit : Measurable[F 0] (fun ω : Noise M.toSamplerData n => ω.1) :=
        (comap_measurable (completedHistory M.toSamplerData n 0)).fst
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      exact Finset.measurable_fun_sum _ fun i _ => (((hf.comp ((measurable_pi_apply i).comp hinit)).sub
        measurable_const).const_mul θ).sub measurable_const
    | succ j ih =>
      rw [hsucc]
      exact ((ih.mono (F.mono j.le_succ) le_rfl).mul
        ((hQ j).mono (deletionSigma_le_completed_succ M.toSamplerData n j) le_rfl)).mul (hA j)
  have hAb (j : ℕ) (ω : Noise M.toSamplerData n) : |A j ω| ≤ exp (θ*(2*B)) :=
    (abs_of_pos (exp_pos _)).le.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (S.abs_birthInnovation_le n j f hb ω)) hθ))
  have hQb (j : ℕ) (ω : Noise M.toSamplerData n) : |Q j ω| ≤ exp (|c| *(2*B^2)) := by
    have hp := S.abs_survivorRefreshMean_le (S.live n ω j) (ω.2 j).1 hb
    have hp2 := S.abs_survivorRefreshMean_le (S.live n ω j) (ω.2 j).1 hbg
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
      let C := θ*(B + |∫ z, f z ∂M.prior|) + |c*σ|
      apply Integrable.of_bound ((hzm 0).mono (F.le _) le_rfl).aestronglyMeasurable
        (exp (∑ _i : Label n, C))
      apply ae_of_all
      intro ω
      simp only [Z,sourceBernsteinProcess,Finset.range_zero,Finset.sum_empty,add_zero,Real.norm_eq_abs,
        abs_of_pos (exp_pos _),exp_le_exp]
      refine Finset.sum_le_sum fun i _ => add_le_add
        (mul_le_mul_of_nonneg_left ?_ hθ) (neg_le_abs _)
      exact ((le_abs_self _).trans (abs_sub _ _)).trans (add_le_add_left (hb _) _)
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
    filter_upwards [hpull, S.condExp_exp_birthInnovation_bernstein n j hf hb hθ hsmall]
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

/-- Finite-horizon crossing estimate for the actual compensated source of G3.13. -/
theorem sourceBernsteinProcess_crossing (n : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) (hsmall : θ*(2*B) < 1) (J : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    a * (runLaw M.toSamplerData n).real {ω | ∃ j ≤ J, a ≤ S.sourceBernsteinProcess n f θ B j ω} ≤ 1 :=
  (nonnegative_supermartingale_crossing (S.sourceBernsteinProcess_supermartingale n hf hb hθ hsmall)
    (fun _ _ => (exp_pos _).le) J ha).trans (S.integral_sourceBernsteinProcess_zero n hf hb hθ hsmall)

end NestedSampling.RefreshSchedule
