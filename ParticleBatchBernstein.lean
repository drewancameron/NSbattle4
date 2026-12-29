module

public import ParticleBatchSource
public import SourceBernstein

/-! # Bernstein supermartingale for paired innovations (G3.13)

The filtration at k contains the first k pairs and the order of batch k+1.
The predictable variance is twice the one-child variance. The increment
bound is 4B, so both initialization and the batches use bernsteinCoeff θ (2B). -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real NestedSampling EvidenceBounds
namespace ParticleReview.Batch
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

def historyFiltration (M : Model d) (n : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Noise M n)) where
  seq k := MeasurableSpace.comap (history M n k) inferInstance
  mono' := monotone_nat_of_le_succ fun k =>
    MeasurableSpace.comap_le_comap_of_eq_comp
      (fun p : History M n (k+1) =>
        (p.1, (fun a : Fin k => p.2.1 a.castSucc), (p.2.1 (Fin.last k)).1))
      (by fun_prop) rfl
  le' k := (history_fresh_preserving M n k).measurable.fst.comap_le

theorem measurable_prediction_history (n k : ℕ) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable[historyFiltration M n k]
      (fun ω => prediction S (live S n ω k) (ω.2 k).1 f) :=
  @measurable_prediction d n M S (Noise M n) (historyFiltration M n k) _ _ _ (measurable_live_history S n k)
    (comap_measurable (history M n k)).snd.snd hf

theorem measurable_innovation_succ (n k : ℕ) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable[historyFiltration M n (k+1)] (innovation S n k f) := by
  have hle := (historyFiltration M n).mono k.le_succ
  have hX := (measurable_live_history S n k).mono hle le_rfl
  have he : Measurable[historyFiltration M n (k+1)] (fun ω : Noise M n => ω.2 k) :=
    (measurable_pi_apply (Fin.last k)).comp (comap_measurable (history M n (k+1))).snd.fst
  have hy := @measurable_pair d n M S (Noise M n) (historyFiltration M n (k+1)) _ _ hX he
  exact ((hf.comp hy.fst).add (hf.comp hy.snd)).sub
    (measurable_const.mul ((measurable_prediction_history S n k hf).mono hle le_rfl))

theorem condExp_exp_innovation_bernstein (n k : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) (hsmall : θ*(4*B) < 1) :
    let μ := runLaw M n
    μ[fun ω => exp (θ * innovation S n k f ω) | historyFiltration M n k] ≤ᵐ[μ]
      fun ω => exp (bernsteinCoeff θ (2*B) * birthPredictableCov S n k f f ω) := by
  dsimp only
  have hbb : BB f := ⟨hf, B, hb⟩
  have h := condExp_exp_bernstein ((historyFiltration M n).le k)
    (measurable_innovation S n k hbb) (abs_innovation_le S n k hb)
    (condExp_innovation S n k hbb) hθ hsmall
  have he : (fun ω => innovation S n k f ω ^ 2) = innovation S n k f * innovation S n k f := by
    ext ω
    simp [sq]
  filter_upwards [h, condExp_innovation_mul S n k hbb hbb] with ω hi hv
  change _ ≤ exp (_ * (runLaw M n)[fun z => innovation S n k f z ^ 2 |
    MeasurableSpace.comap (history M n k) inferInstance] ω) at hi
  rw [he,hv] at hi
  rw [bernsteinCoeff, show 2*(2*B) = 4*B by ring]
  exact hi

/-- The initial factor and all subsequent factors are accumulated on the same
row. The first sum uses the original N iid samples, before any replacement. -/
def sourceBernsteinProcess (n : ℕ) (f : Point d → ℝ)
    (θ B : ℝ) (k : ℕ) (ω : Noise M n) : ℝ :=
  exp ((∑ i : Label (n+1), (θ * (f (ω.1 i) - ∫ z, f z ∂M.prior) -
    bernsteinCoeff θ (2*B) * variance f M.prior)) +
    ∑ j ∈ Finset.range k, (θ * innovation S n j f ω -
      bernsteinCoeff θ (2*B) * birthPredictableCov S n j f f ω))

/-- The actual iid cloud pays the initial variance term in the same exponential
supermartingale that will cover the completed births. -/
theorem integral_sourceBernsteinProcess_zero (n : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) (hsmall : θ*(4*B) < 1) :
    (∫ ω, sourceBernsteinProcess S n f θ B 0 ω ∂runLaw M n) ≤ 1 := by
  have hb' : ∀ z, |f z| ≤ 2*B := fun z => by linarith [abs_nonneg (f z), hb z]
  have h := NestedSampling.integral_sourceBernsteinProcess_zero M.toSamplerData (n+1)
    hf hb' hθ (by rwa [show 2*(2*B) = 4*B by ring])
  let Z (X : Label (n+1) → Point d) := exp (∑ i, (θ * (f (X i) - ∫ z, f z ∂M.prior) -
    bernsteinCoeff θ (2*B) * variance f M.prior))
  simp only [sourceBernsteinProcess, NestedSampling.sourceBernsteinProcess,
    Finset.range_zero, Finset.sum_empty, add_zero, runLaw, NestedSampling.runLaw] at h ⊢
  rw [integral_fun_fst Z,probReal_univ,one_smul] at h ⊢
  exact h

theorem sourceBernsteinProcess_supermartingale (n : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) (hsmall : θ*(4*B) < 1) :
    Supermartingale (sourceBernsteinProcess S n f θ B) (historyFiltration M n) (runLaw M n) := by
  let Z := sourceBernsteinProcess S n f θ B
  let μ := runLaw M n
  let F := historyFiltration M n
  let c := bernsteinCoeff θ (2*B)
  let I (j : ℕ) := innovation S n j f
  let V (j : ℕ) := birthPredictableCov S n j f f
  let A (j : ℕ) (ω : Noise M n) := exp (θ * I j ω)
  let Q (j : ℕ) (ω : Noise M n) := exp (-(c*V j ω))
  let σ := variance f M.prior
  have hB₀ := (abs_nonneg _).trans (hb 0)
  have hbg (z) : |(f*f) z| ≤ B^2 := by
    simp only [Pi.mul_apply, abs_mul, sq]
    exact mul_le_mul (hb z) (hb z) (abs_nonneg _) hB₀
  have hP (j : ℕ) := measurable_prediction_history S n j hf
  have hV (j : ℕ) : Measurable[F j] (V j) :=
    measurable_const.mul ((measurable_prediction_history S n j (hf.mul hf)).sub
      ((hP j).mul (hP j)))
  have hI (j : ℕ) : Measurable[F (j+1)] (I j) := measurable_innovation_succ S n j hf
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
      have hinit : Measurable[F 0] (fun ω : Noise M n => ω.1) :=
        (comap_measurable (history M n 0)).fst
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      exact Finset.measurable_fun_sum _ fun i _ => (((hf.comp ((measurable_pi_apply i).comp hinit)).sub
        measurable_const).const_mul θ).sub measurable_const
    | succ j ih =>
      rw [hsucc]
      exact ((ih.mono (F.mono j.le_succ) le_rfl).mul
        ((hQ j).mono (F.mono j.le_succ) le_rfl)).mul (hA j)
  have hAb (j : ℕ) (ω : Noise M n) : |A j ω| ≤ exp (θ*(4*B)) :=
    (abs_of_pos (exp_pos _)).le.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_innovation_le S n j hb ω)) hθ))
  have hQb (j : ℕ) (ω : Noise M n) : |Q j ω| ≤ exp (|c| *(4*B^2)) := by
    have hp := abs_prediction_le S (live S n ω j) (ω.2 j).1 hb
    have hp2 := abs_prediction_le S (live S n ω j) (ω.2 j).1 hbg
    have hcov : |V j ω| ≤ 4*B^2 := by
      simp only [V,birthPredictableCov,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have h := abs_sub (prediction S (live S n ω j) (ω.2 j).1 (f*f))
        (prediction S (live S n ω j) (ω.2 j).1 f * prediction S (live S n ω j) (ω.2 j).1 f)
      rw [abs_mul] at h
      linarith only [h,hp2,mul_le_mul hp hp (abs_nonneg _) hB₀]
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
        (exp (∑ _i : Label (n+1), C))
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
    filter_upwards [hpull, condExp_exp_innovation_bernstein S n j hf hb hθ hsmall]
      with ω he hm
    rw [he]
    change (Z j ω * Q j ω) * μ[A j | F j] ω ≤ _
    have hpos : 0 ≤ Z j ω * Q j ω := mul_nonneg (exp_pos _).le (exp_pos _).le
    apply (mul_le_mul_of_nonneg_left hm hpos).trans_eq
    change Z j ω * exp (-(c*V j ω)) * exp (c*V j ω) = _
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  exact h

/-- Finite-horizon crossing estimate for the actual compensated source of G3.13. -/
theorem sourceBernsteinProcess_crossing (n : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) (hsmall : θ*(4*B) < 1) (J : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    a * (runLaw M n).real {ω | ∃ j ≤ J, a ≤ sourceBernsteinProcess S n f θ B j ω} ≤ 1 :=
  (nonnegative_supermartingale_crossing (sourceBernsteinProcess_supermartingale S n hf hb hθ hsmall)
    (fun _ _ => (exp_pos _).le) J ha).trans (integral_sourceBernsteinProcess_zero S n hf hb hθ hsmall)

end ParticleReview.Batch
