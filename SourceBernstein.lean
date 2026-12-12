module

public import BirthBracket
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Probability.Martingale.OptionalStopping

/-! # Conditional Bernstein bound for a single birth innovation (G3.13) -/

@[expose] public section
noncomputable section
open MeasureTheory Real ProbabilityTheory

namespace NestedSampling
variable {d : ℕ}

private theorem exp_le_bernstein_quadratic {u b : ℝ} (h : |u| ≤ b) (hb : b < 1) :
    exp u ≤ 1 + u + u^2/(2*(1-b)) := by
  have hb₀ : 0 ≤ b := (abs_nonneg _).trans h
  have hs := Real.summable_pow_div_factorial u
  have hgeom := hasSum_geometric_of_lt_one hb₀ hb
  have htail (j : ℕ) : u^(j+2)/(j+2).factorial ≤ (u^2 / 2) * b^j := calc
    _ ≤ |u|^(j+2)/(j+2).factorial := by
      rw [← abs_pow]
      exact div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |u|^(j+2)/2 := by
      gcongr
      have htwo := Nat.factorial_le (by omega : 2 ≤ j+2)
      exact_mod_cast (by simpa using htwo : 2 ≤ (j+2).factorial)
    _ ≤ _ := by
      rw [pow_add, sq_abs]
      calc
        |u|^j * u^2 / 2 = (u^2/2) * |u|^j := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h j) (by positivity)
  have hsum := ((summable_nat_add_iff 2).mpr hs).tsum_le_tsum htail
    (hgeom.summable.mul_left (u^2/2))
  rw [tsum_mul_left, hgeom.tsum_eq] at hsum
  have hx := (hs.sum_add_tsum_nat_add 2).trans (NormedSpace.expSeries_div_hasSum_exp u).tsum_eq
  rw [← Real.exp_eq_exp_ℝ] at hx
  norm_num [Finset.sum_range_succ] at hx
  rw [← hx]
  refine add_le_add_right (hsum.trans_eq ?_) _
  rw [div_mul_eq_div_div, div_eq_mul_inv (u^2/2)]

/-- Conditional Bernstein estimate for a centred real increment with a deterministic
absolute bound. Both conditional moments use the same sub-sigma-field. -/
theorem condExp_exp_bernstein {Ω : Type*} {F : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hF : F ≤ m₀) {X : Ω → ℝ}
    (hX : Measurable X) {b : ℝ} (hb : ∀ ω, |X ω| ≤ b) (hcen : μ[X | F] =ᵐ[μ] 0)
    {θ : ℝ} (hθ : 0 ≤ θ) (hsmall : θ*b < 1) :
    μ[fun ω => exp (θ * X ω) | F] ≤ᵐ[μ]
      fun ω => exp (θ^2/(2*(1-θ*b)) * μ[fun z => X z ^ 2 | F] ω) := by
  let c := θ^2/(2*(1-θ*b))
  let X2 := fun z => X z ^ 2
  have hi : Integrable X μ := .of_bound hX.aestronglyMeasurable b (ae_of_all _ hb)
  have h₂ : Integrable X2 μ := (MemLp.of_bound (p := 2) hX.aestronglyMeasurable b (ae_of_all _ hb)).integrable_sq
  have hE : Integrable (fun ω => exp (θ * X ω)) μ := .of_bound
    ((hX.const_mul θ).exp.aestronglyMeasurable) (exp (θ*b))
    (ae_of_all _ fun ω => (abs_of_pos (exp_pos _)).le.trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb ω)) hθ)))
  have hθX := hi.smul θ
  have hcx := h₂.smul c
  have hlin : Integrable ((fun _ : Ω => (1:ℝ)) + θ • X) μ := (integrable_const _).add hθX
  have hp (ω) : exp (θ * X ω) ≤ ((fun _ : Ω => (1:ℝ)) + θ • X + c • X2) ω := by
    have h := exp_le_bernstein_quadratic (u := θ*X ω) (b := θ*b)
      (by rw [abs_mul, abs_of_nonneg hθ]; exact mul_le_mul_of_nonneg_left (hb ω) hθ) hsmall
    exact h.trans_eq (by dsimp [X2,c]; ring)
  have hle := condExp_mono (m := F) hE (hlin.add hcx) (ae_of_all _ hp)
  filter_upwards [hle, condExp_add hlin hcx F, condExp_add (integrable_const (1 : ℝ) (μ := μ)) hθX F,
    condExp_smul θ X F (μ := μ), condExp_smul c X2 F (μ := μ), hcen] with ω hω h₁ h₂ h₃ h₄ h₀
  rw [h₁, Pi.add_apply, h₂, Pi.add_apply, h₃, h₄, condExp_const hF] at hω
  simp only [Pi.smul_apply, smul_eq_mul, h₀, Pi.zero_apply, mul_zero, add_zero] at hω
  exact hω.trans (by simpa only [add_comm] using add_one_le_exp (c*μ[X2 | F] ω))

/-- Before the survivor seed and attempt draws of event k+1, the conditional
variance in the Bernstein estimate is exactly the survivor mixture covariance. -/
theorem condExp_exp_birthInnovation_bernstein (D : SamplerData d) (n k : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) (hsmall : θ*(2*B) < 1) :
    let μ := runLaw D n
    let F := deletionSigma D n k
    μ[fun ω => exp (θ * birthInnovation D n k f ω) | F] ≤ᵐ[μ]
      fun ω => exp (θ^2 / (2*(1-θ*(2*B))) * birthPredictableCov D n k f f ω) := by
  dsimp only
  have hF := (deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _)
  have h := condExp_exp_bernstein hF ((measurable_birthInnovation_completed D n k f hf ⟨B,hb⟩).mono
    ((completedFiltration D n).le _) le_rfl) (abs_birthInnovation_le D n k f hb)
    (condExp_birthInnovation_deletion D n k f hf ⟨B,hb⟩) hθ hsmall
  have hsq := condExp_birthInnovation_mul D n k f f hf hf ⟨B,hb⟩ ⟨B,hb⟩
  have he : (fun ω => birthInnovation D n k f ω ^ 2) = birthInnovation D n k f * birthInnovation D n k f := by
    ext ω
    simp [sq]
  filter_upwards [h, hsq] with ω hi hv
  change _ ≤ exp (_ * (runLaw D n)[fun z => birthInnovation D n k f z ^ 2 | deletionSigma D n k] ω) at hi
  rwa [he,hv] at hi

/-- Finite-horizon maximal inequality for a nonnegative supermartingale with a
possibly random starting value, obtained by stopping at its first crossing. -/
theorem nonnegative_supermartingale_crossing {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ℕ m₀} {Z : ℕ → Ω → ℝ}
    (hZ : Supermartingale Z F μ) (hpos : ∀ j ω, 0 ≤ Z j ω) (J : ℕ)
    {a : ℝ} (ha : 0 ≤ a) :
    a * μ.real {ω | ∃ j ≤ J, a ≤ Z j ω} ≤ ∫ ω, Z 0 ω ∂μ := by
  let τ (ω : Ω) : WithTop ℕ := ((hittingBtwn Z (Set.Ici a) 0 J ω : ℕ) : WithTop ℕ)
  have hτ : IsStoppingTime F τ := hZ.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hτJ (ω) : τ ω ≤ J := WithTop.coe_le_coe.mpr (hittingBtwn_le ω)
  have hi := integrable_stoppedValue ℕ hτ hZ.integrable hτJ
  have hle := hZ.neg.expected_stoppedValue_mono (isStoppingTime_const F 0) hτ
    (fun ω => by change ((0 : ℕ) : WithTop ℕ) ≤ τ ω; exact bot_le) hτJ
  have he : stoppedValue (-Z) τ = -stoppedValue Z τ := rfl
  rw [stoppedValue_const, he] at hle
  simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff] at hle
  change _ ≤ ∫ ω, Z 0 ω ∂μ
  have hstop : (∫ ω, stoppedValue Z τ ω ∂μ) ≤ ∫ ω, Z 0 ω ∂μ := by
    simpa using hle
  have hsub : {ω | ∃ j ≤ J, a ≤ Z j ω} ⊆ {ω | a ≤ stoppedValue Z τ ω} := by
    rintro ω ⟨j,hj,h⟩
    exact stoppedValue_hittingBtwn_mem (s := Set.Ici a) ⟨j, ⟨Nat.zero_le _,hj⟩, h⟩
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun ω => hpos (τ ω).untopA ω) hi a
  exact (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hsub) ha).trans (hm.trans hstop)

/-- The coefficient multiplying each conditional variance in the exponential
Bernstein supermartingale for increments bounded in absolute value by 2B. -/
def bernsteinCoeff (θ B : ℝ) : ℝ := θ^2 / (2*(1-θ*(2*B)))

/-- The initial factor and all subsequent factors are accumulated on the same
row. The first sum uses the original N iid samples, before any replacement. -/
def sourceBernsteinProcess (D : SamplerData d) (n : ℕ) (f : Point d → ℝ)
    (θ B : ℝ) (k : ℕ) (ω : Noise D n) : ℝ :=
  exp ((∑ i : Label n, (θ * (f (ω.1 i) - ∫ z, f z ∂D.prior) -
    bernsteinCoeff θ B * variance f D.prior)) +
    ∑ j ∈ Finset.range k, (θ * birthInnovation D n j f ω -
      bernsteinCoeff θ B * birthPredictableCov D n j f f ω))

private theorem integral_exp_centered_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) (hsmall : θ*(2*B) < 1) :
    (∫ z, exp (θ*(f z-∫ y, f y ∂μ) - bernsteinCoeff θ B * variance f μ) ∂μ) ≤ 1 := by
  let X := fun z => f z - ∫ y, f y ∂μ
  let c := bernsteinCoeff θ B
  let σ := variance f μ
  have hX : Measurable X := hf.sub measurable_const
  have hi : Integrable f μ := .of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  have hX2 : MemLp X 2 μ := (MemLp.of_bound (p := 2) (μ := μ) hf.aestronglyMeasurable B (ae_of_all _ hb)).sub
    (memLp_const (μ := μ) (∫ y, f y ∂μ))
  have hXi : Integrable X μ := hi.sub (integrable_const _)
  have hXmean : (∫ z, X z ∂μ) = 0 := by simp [X, integral_sub hi (integrable_const _)]
  have hXm : ∀ z, |X z| ≤ 2*B := by
    have hπ : |∫ y, f y ∂μ| ≤ B := by
      simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := μ) (f := f) (ae_of_all μ hb)
    exact fun z => (abs_sub _ _).trans (by linarith [hb z])
  have hE : Integrable (fun z => exp (θ * X z)) μ := .of_bound
    (hX.const_mul _).exp.aestronglyMeasurable (exp (θ*(2*B))) (ae_of_all _ fun z =>
      (abs_of_pos (exp_pos _)).le.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (hXm z)) hθ)))
  have hEX : (∫ z, exp (θ * X z) ∂μ) ≤ exp (c*σ) := calc
    _ ≤ ∫ z, 1 + θ * X z + c * (X z)^2 ∂μ := by
      apply integral_mono hE (((integrable_const _).add ((hi.sub (integrable_const _)).const_mul θ)).add
        (hX2.integrable_sq.const_mul c))
      intro z
      exact (exp_le_bernstein_quadratic (u := θ*X z) (b := θ*(2*B))
        (by rw [abs_mul, abs_of_nonneg hθ]; exact mul_le_mul_of_nonneg_left (hXm z) hθ) hsmall).trans_eq
          (by dsimp [X,c,bernsteinCoeff]; ring)
    _ = 1 + c*σ := by
      have hlin : Integrable (fun z => 1 + θ*X z) μ := (integrable_const _).add (hXi.const_mul _)
      rw [integral_add hlin (hX2.integrable_sq.const_mul c), integral_add (integrable_const _) (hXi.const_mul _),
        integral_const_mul, integral_const_mul, hXmean, integral_const]
      simp [σ, variance_eq_integral hf.aemeasurable, X]
    _ ≤ _ := by simpa only [add_comm] using add_one_le_exp (c*σ)
  change (∫ z, exp (θ*X z - c*σ) ∂μ) ≤ 1
  simp_rw [exp_sub]
  rw [integral_div]
  exact (div_le_one (exp_pos _)).mpr hEX

/-- The actual iid cloud pays the initial variance term in the same exponential
supermartingale that will cover the completed births. -/
theorem integral_sourceBernsteinProcess_zero (D : SamplerData d) (n : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) (hsmall : θ*(2*B) < 1) :
    (∫ ω, sourceBernsteinProcess D n f θ B 0 ω ∂runLaw D n) ≤ 1 := by
  let Z z := exp (θ * (f z - ∫ y, f y ∂D.prior) - bernsteinCoeff θ B * variance f D.prior)
  have hZ := integral_exp_centered_le (μ := D.prior) hf hb hθ hsmall
  simp only [sourceBernsteinProcess, Finset.range_zero, Finset.sum_empty, add_zero, Real.exp_sum, runLaw]
  rw [integral_fun_fst (fun X : Label n → Point d => ∏ i, Z (X i))]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [integral_fintype_prod_eq_pow]
  exact pow_le_one₀ (integral_nonneg fun z => (exp_pos _ : 0 < Z z).le) hZ

/-- The initial cloud and the compensated birth exponentials form a nonnegative
supermartingale in the completed-event filtration. The one-step bound first
conditions on the freshly revealed deletion order. -/
theorem sourceBernsteinProcess_supermartingale (D : SamplerData d) (n : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) (hsmall : θ*(2*B) < 1) :
    Supermartingale (sourceBernsteinProcess D n f θ B) (completedFiltration D n) (runLaw D n) := by
  let Z := sourceBernsteinProcess D n f θ B
  let μ := runLaw D n
  let F := completedFiltration D n
  let G := deletionSigma D n
  let c := bernsteinCoeff θ B
  let I (j : ℕ) := birthInnovation D n j f
  let V (j : ℕ) := birthPredictableCov D n j f f
  let A (j : ℕ) (ω : Noise D n) := exp (θ * I j ω)
  let Q (j : ℕ) (ω : Noise D n) := exp (-(c*V j ω))
  let σ := variance f D.prior
  have hB₀ := (abs_nonneg _).trans (hb 0)
  have hbf : ∃ C : ℝ, ∀ z, |f z| ≤ C := ⟨B,hb⟩
  have hbg (z) : |(f*f) z| ≤ B^2 := by
    simp only [Pi.mul_apply, abs_mul, sq]
    exact mul_le_mul (hb z) (hb z) (abs_nonneg _) hB₀
  have hP (j : ℕ) := (borelBirthLaw D n j f hf hbf).1
  have hV (j : ℕ) : Measurable[G j] (V j) :=
    ((borelBirthLaw D n j (f*f) (hf.mul hf) ⟨_,hbg⟩).1).sub ((hP j).mul (hP j))
  have hI (j : ℕ) : Measurable[F (j+1)] (I j) := measurable_birthInnovation_completed D n j f hf hbf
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
      have hinit : Measurable[F 0] (fun ω : Noise D n => ω.1) :=
        (comap_measurable (completedHistory D n 0)).fst
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      exact Finset.measurable_fun_sum _ fun i _ => (((hf.comp ((measurable_pi_apply i).comp hinit)).sub
        measurable_const).const_mul θ).sub measurable_const
    | succ j ih =>
      rw [hsucc]
      exact ((ih.mono (F.mono j.le_succ) le_rfl).mul
        ((hQ j).mono (deletionSigma_le_completed_succ D n j) le_rfl)).mul (hA j)
  have hAb (j : ℕ) (ω : Noise D n) : |A j ω| ≤ exp (θ*(2*B)) :=
    (abs_of_pos (exp_pos _)).le.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_birthInnovation_le D n j f hb ω)) hθ))
  have hQb (j : ℕ) (ω : Noise D n) : |Q j ω| ≤ exp (|c| *(2*B^2)) := by
    have hp := abs_survivorBirthMean_le D (live D n ω j) (ω.2 j).1 f hb
    have hp2 := abs_survivorBirthMean_le D (live D n ω j) (ω.2 j).1 (f*f) hbg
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
  have hQm (j) : AEStronglyMeasurable (Q j) μ := ((hQ j).mono ((deletionSigma_le_completed_succ D n j).trans (F.le _)) le_rfl).aestronglyMeasurable
  have hzi (j : ℕ) : Integrable (Z j) μ := by
    induction j with
    | zero =>
      let C := θ*(B + |∫ z, f z ∂D.prior|) + |c*σ|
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
  have hFG := completed_le_deletionSigma D n j
  have hG := (deletionSigma_le_completed_succ D n j).trans (F.le _)
  have hZQ : Measurable[G j] (Z j * Q j) := ((hzm j).mono hFG le_rfl).mul (hQ j)
  have hpull := condExp_mul_of_stronglyMeasurable_left hZQ.stronglyMeasurable
    ((hsucc j) ▸ (hzi (j+1))) (hiA j)
  have h : μ[Z (j+1) | G j] ≤ᵐ[μ] Z j := by
    rw [hsucc]
    filter_upwards [hpull, condExp_exp_birthInnovation_bernstein D n j hf hb hθ hsmall]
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
theorem sourceBernsteinProcess_crossing (D : SamplerData d) (n : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) (hsmall : θ*(2*B) < 1) (J : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    a * (runLaw D n).real {ω | ∃ j ≤ J, a ≤ sourceBernsteinProcess D n f θ B j ω} ≤ 1 :=
  (nonnegative_supermartingale_crossing (sourceBernsteinProcess_supermartingale D n hf hb hθ hsmall)
    (fun _ _ => (exp_pos _).le) J ha).trans (integral_sourceBernsteinProcess_zero D n hf hb hθ hsmall)

end NestedSampling
