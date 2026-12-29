module

public import ParticleGrowingChildInnovation
public import SourceBernstein

/-! # Bernstein supermartingale on consecutive child ticks

For G3.13 the conditional bound is 2B on every width, since each child is
revealed individually. The iid cloud and all child increments use the same
coefficient. The variance charged at each tick is the covariance of one
draw from the batch's frozen child law. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real NestedSampling EvidenceBounds
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M) (k : Width n)

theorem condExp_exp_childInnovation_bernstein (q : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) (hsmall : θ*(2*B) < 1) :
    let μ := runLaw M k
    μ[fun ω => exp (θ * childInnovation S k q f ω) | childFiltration M k q] ≤ᵐ[μ]
      fun ω => exp (bernsteinCoeff θ B * birthPredictableCov S k (batchIndex k q) f f ω) := by
  dsimp only
  have hbb : BB f := ⟨hf, B, hb⟩
  have h := condExp_exp_bernstein ((childFiltration M k).le q)
    (measurable_childInnovation S k q hf) (abs_childInnovation_le S k q hb)
    (condExp_childInnovation S k q hbb) hθ hsmall
  have he : (fun ω => childInnovation S k q f ω ^ 2) =
      childInnovation S k q f * childInnovation S k q f := by
    ext ω
    simp [sq]
  filter_upwards [h, condExp_childInnovation_cov S k q hbb hbb] with ω hi hv
  change _ ≤ exp (_ * (runLaw M k)[fun z => childInnovation S k q f z ^ 2 |
    childFiltration M k q] ω) at hi
  rw [he,hv] at hi
  exact hi

/-- At tick q this exponent includes all N initial samples and q births. -/
def sourceBernsteinProcess (f : Point d → ℝ) (θ B : ℝ) (q : ℕ) (ω : Noise M k) : ℝ :=
  exp ((∑ i : Label n, (θ * (f (ω.1 i) - ∫ z, f z ∂M.prior) -
    bernsteinCoeff θ B * variance f M.prior)) +
    ∑ l ∈ Finset.range q, (θ * childInnovation S k l f ω -
      bernsteinCoeff θ B * birthPredictableCov S k (batchIndex k l) f f ω))

theorem integral_sourceBernsteinProcess_zero
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) (hsmall : θ*(2*B) < 1) :
    (∫ ω, sourceBernsteinProcess S k f θ B 0 ω ∂runLaw M k) ≤ 1 := by
  have h := NestedSampling.integral_sourceBernsteinProcess_zero M.toSamplerData n hf hb hθ hsmall
  let Z (X : Label n → Point d) := exp (∑ i, (θ * (f (X i) - ∫ z, f z ∂M.prior) -
    bernsteinCoeff θ B * variance f M.prior))
  simp only [sourceBernsteinProcess, NestedSampling.sourceBernsteinProcess,
    Finset.range_zero, Finset.sum_empty, add_zero, runLaw, NestedSampling.runLaw] at h ⊢
  rw [integral_fun_fst Z,probReal_univ,one_smul] at h ⊢
  exact h

theorem sourceBernsteinProcess_supermartingale
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) (hsmall : θ*(2*B) < 1) :
    Supermartingale (sourceBernsteinProcess S k f θ B) (childFiltration M k) (runLaw M k) := by
  let Z := sourceBernsteinProcess S k f θ B
  let μ := runLaw M k
  let F := childFiltration M k
  let c := bernsteinCoeff θ B
  let I (j : ℕ) := childInnovation S k j f
  let V (j : ℕ) := birthPredictableCov S k (batchIndex k j) f f
  let A (j : ℕ) (ω : Noise M k) := exp (θ * I j ω)
  let Q (j : ℕ) (ω : Noise M k) := exp (-(c*V j ω))
  let σ := variance f M.prior
  have hB₀ := (abs_nonneg _).trans (hb 0)
  have hbg (z) : |(f*f) z| ≤ B^2 := by
    simp only [Pi.mul_apply, abs_mul, sq]
    exact mul_le_mul (hb z) (hb z) (abs_nonneg _) hB₀
  have hV (j : ℕ) : Measurable[F j] (V j) := measurable_childCov S k j hf hf
  have hI (j : ℕ) : Measurable[F (j+1)] (I j) := measurable_childInnovation_succ S k j hf
  have hA (j : ℕ) : Measurable[F (j+1)] (A j) := ((hI j).const_mul θ).exp
  have hQ (j : ℕ) : Measurable[F j] (Q j) := ((hV j).const_mul c).neg.exp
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
      have hinit : Measurable[F 0] (fun ω : Noise M k => ω.1) :=
        (comap_measurable (childHistory M k (batchIndex k 0) (childSlot k 0))).fst.fst
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      exact Finset.measurable_fun_sum _ fun i _ => (((hf.comp ((measurable_pi_apply i).comp hinit)).sub
        measurable_const).const_mul θ).sub measurable_const
    | succ j ih =>
      rw [hsucc]
      exact ((ih.mono (F.mono j.le_succ) le_rfl).mul
        ((hQ j).mono (F.mono j.le_succ) le_rfl)).mul (hA j)
  have hAb (j : ℕ) (ω : Noise M k) : |A j ω| ≤ exp (θ*(2*B)) :=
    (abs_of_pos (exp_pos _)).le.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_childInnovation_le S k j hb ω)) hθ))
  have hQb (j : ℕ) (ω : Noise M k) : |Q j ω| ≤ exp (|c| *(2*B^2)) := by
    have hp := abs_prediction_le S k (live S k ω (batchIndex k j)) (ω.2 (batchIndex k j)).1 hb
    have hp2 := abs_prediction_le S k (live S k ω (batchIndex k j)) (ω.2 (batchIndex k j)).1 hbg
    have hcov : |V j ω| ≤ 2*B^2 := by
      refine (abs_sub ..).trans ?_
      rw [abs_mul]
      exact (add_le_add hp2 (mul_le_mul hp hp (abs_nonneg _) hB₀)).trans_eq (by ring)
    unfold Q
    rw [abs_of_pos (exp_pos _), exp_le_exp]
    exact (neg_le_abs _).trans ((abs_mul ..).le.trans (mul_le_mul_of_nonneg_left hcov (abs_nonneg _)))
  have hiA (j) : Integrable (A j) μ := .of_bound ((hA j).mono (F.le _) le_rfl).aestronglyMeasurable
    _ (ae_of_all _ (hAb j))
  have hBoundQ (j) := ae_of_all μ (hQb j)
  have hQm (j) : AEStronglyMeasurable (Q j) μ := ((hQ j).mono (F.le _) le_rfl).aestronglyMeasurable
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
  have hZQ : Measurable[F j] (Z j * Q j) := (hzm j).mul (hQ j)
  have hpull := condExp_mul_of_stronglyMeasurable_left hZQ.stronglyMeasurable
    ((hsucc j) ▸ (hzi (j+1))) (hiA j)
  have h : μ[Z (j+1) | F j] ≤ᵐ[μ] Z j := by
    rw [hsucc]
    filter_upwards [hpull, condExp_exp_childInnovation_bernstein S k j hf hb hθ hsmall]
      with ω he hm
    rw [he]
    change (Z j ω * Q j ω) * μ[A j | F j] ω ≤ _
    have hpos : 0 ≤ Z j ω * Q j ω := mul_nonneg (exp_pos _).le (exp_pos _).le
    apply (mul_le_mul_of_nonneg_left hm hpos).trans_eq
    change Z j ω * exp (-(c*V j ω)) * exp (c*V j ω) = _
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  exact h

/-- Finite-horizon crossing estimate for the actual compensated source of G3.13. -/
theorem sourceBernsteinProcess_crossing
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) (hsmall : θ*(2*B) < 1) (J : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    a * (runLaw M k).real {ω | ∃ j ≤ J, a ≤ sourceBernsteinProcess S k f θ B j ω} ≤ 1 :=
  (nonnegative_supermartingale_crossing (sourceBernsteinProcess_supermartingale S k hf hb hθ hsmall)
    (fun _ _ => (exp_pos _).le) J ha).trans (integral_sourceBernsteinProcess_zero S k hf hb hθ hsmall)

end ParticleReview.Growing
