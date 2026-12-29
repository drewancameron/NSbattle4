module

public import ParticleAdaptiveDensity
public import ParticleAdaptiveGaussian

/-! # Target A. Uniform perturbation of the Gaussian walk

If both covariances exceed mI, divide either one by
u = 1 + ‖A-B‖/m. The resulting covariance is below both A and B
and becomes an upper bound after multiplication by u². Its Gaussian
therefore yields a common component of mass at least u^(-d).
This avoids differentiating any density or testing continuity of a
Borel function at a proposed point. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix WithLp NestedSampling
open scoped MatrixOrder Matrix.Norms.L2Operator ENNReal RealInnerProductSpace
namespace ParticleReview

variable {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} {m : ℝ}

private theorem symmetric_le_norm (ha : A.IsHermitian) : A ≤ ‖A‖ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [Matrix.le_iff,Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.PosSemidef.one.smul (norm_nonneg A)).isHermitian.sub ha,?_⟩
  intro v
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_nonneg]
  let x : Point d := toLp 2 v
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have h : ⟪T x, x⟫ ≤ ‖A‖ * ⟪x, x⟫ := by
    calc
      _ ≤ ‖T x‖ * ‖x‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ ‖T‖ * ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg _)
      _ = _ := by rw [real_inner_self_eq_norm_sq,sq,mul_assoc,l2_opNorm_toEuclideanCLM]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,T,x,
    Matrix.toEuclideanCLM_toLp] at h
  simpa only [star_trivial] using h

private theorem relative_covariance (hm : 0 < m) (ha : m • 1 ≤ A) (hb : m • 1 ≤ B) :
    A ≤ (1 + ‖A-B‖ / m) • B := by
  have h := symmetric_le_norm
    ((posDef_of_scalar_lower hm ha).isHermitian.sub (posDef_of_scalar_lower hm hb).isHermitian)
  have hu := smul_le_smul_of_nonneg_left hb (div_nonneg (norm_nonneg (A-B)) hm.le)
  rw [smul_smul,div_mul_cancel₀ _ hm.ne'] at hu
  rw [add_smul,one_smul,add_comm,← sub_le_iff_le_add]
  exact h.trans hu

private theorem gaussian_sandwich (ha : A.PosDef) (hb : B.PosDef)
    {u : ℝ} (hu : 0 < u) (hab : A ≤ B) (hba : B ≤ (u^2) • A) :
    multivariateGaussian 0 A ≤ ENNReal.ofReal (u^d) • multivariateGaussian 0 B := by
  apply gaussianMeasure_le_of_le ha hb hab
  apply (gaussian_sqrt_det_mono hb (ha.smul (pow_pos hu 2)) hba).trans
  rw [det_smul,Fintype.card_fin,← pow_mul,mul_comm 2 d,pow_mul,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (pow_pos hu _).le,mul_comm]

private theorem gaussian_common (hm : 0 < m) (ha : m • 1 ≤ A) (hb : m • 1 ≤ B) :
    let u := 1 + ‖A-B‖ / m
    let Q := multivariateGaussian 0 (u⁻¹ • B)
    Q ≤ ENNReal.ofReal (u^d) • multivariateGaussian 0 A ∧
      Q ≤ ENNReal.ofReal (u^d) • multivariateGaussian 0 B := by
  intro u Q
  have hu : 0 < u := by unfold u; positivity
  have hj : 1 ≤ u := le_add_of_nonneg_right (by positivity)
  have ha' := posDef_of_scalar_lower hm ha
  have hb' := posDef_of_scalar_lower hm hb
  have hba : B ≤ u • A := by simpa only [norm_sub_rev B A] using relative_covariance hm hb ha
  have hbb : B ≤ u • B := by
    simpa using smul_le_smul_of_nonneg_right hj hb'.posSemidef.nonneg
  have he : (u^2) • u⁻¹ • B = u • B := by
    rw [smul_smul,sq,mul_assoc,mul_inv_cancel₀ hu.ne',mul_one]
  have hr := hb'.smul (inv_pos.mpr hu)
  exact ⟨gaussian_sandwich hr ha' hu ((inv_smul_le_iff_of_pos hu).mpr hba)
      (he.symm ▸ relative_covariance hm ha hb),
    gaussian_sandwich hr hb' hu ((inv_smul_le_iff_of_pos hu).mpr hbb)
      (he.symm ▸ hbb)⟩

private theorem common_component {μ ν ρ : Measure (Point d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {K : ℝ} (hk : 0 < K) (hμ : ρ ≤ ENNReal.ofReal K • μ) (hν : ρ ≤ ENNReal.ofReal K • ν)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ 2 * (1 - K⁻¹) := by
  have hi (σ : Measure (Point d)) [IsProbabilityMeasure σ] : Integrable f σ :=
    .of_bound hf.aestronglyMeasurable 1 (ae_of_all _ bf)
  have hh (σ : Measure (Point d)) [IsProbabilityMeasure σ]
      (hs : ρ ≤ ENNReal.ofReal K • σ) :
      |(∫ x, f x ∂ρ) - K * ∫ x, f x ∂σ| ≤ K - 1 := by
    have hp := integral_mono_measure hs (f := fun x => 1 + f x)
      (ae_of_all _ fun x => by change 0 ≤ 1 + f x; linarith [(abs_le.mp (bf x)).1])
      (((integrable_const (1 : ℝ)).add (hi σ)).smul_measure ENNReal.ofReal_ne_top)
    have hn := integral_mono_measure hs (f := fun x => 1 - f x)
      (ae_of_all _ fun x => sub_nonneg.mpr (abs_le.mp (bf x)).2)
      (((integrable_const (1 : ℝ)).sub (hi σ)).smul_measure ENNReal.ofReal_ne_top)
    rw [integral_smul_measure,ENNReal.toReal_ofReal hk.le,smul_eq_mul,
      integral_add (integrable_const _) (hi ρ),integral_add (integrable_const _) (hi σ)] at hp
    rw [integral_smul_measure,ENNReal.toReal_ofReal hk.le,smul_eq_mul,
      integral_sub (integrable_const _) (hi ρ),integral_sub (integrable_const _) (hi σ)] at hn
    simp only [integral_const,probReal_univ,one_smul] at hp hn
    rw [abs_le]
    constructor <;> linarith
  apply (mul_le_mul_iff_right₀ hk).mp
  rw [← abs_of_pos hk,← abs_mul,abs_of_pos hk,mul_sub]
  apply (abs_sub_le _ (∫ x, f x ∂ρ) _).trans
  rw [abs_sub_comm _ (∫ x, f x ∂ρ)]
  exact (add_le_add (hh μ hμ) (hh ν hν)).trans_eq (by field_simp; ring)

/-- Uniform over all unit bounded Borel functions, requiring a lower
spectral bound only. The two matrices need not share any eigenvectors. -/
theorem gaussianIntegral_lipschitz (hm : 0 < m) (ha : m • 1 ≤ A) (hb : m • 1 ≤ B)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) :
    |(∫ x, f x ∂multivariateGaussian 0 A) - ∫ x, f x ∂multivariateGaussian 0 B| ≤
      (2*d/m) * ‖A-B‖ := by
  let t := ‖A-B‖/m
  have ht : 0 ≤ t := by unfold t; positivity
  obtain ⟨ha',hb'⟩ := gaussian_common hm ha hb
  apply (common_component (by change 0 < (1+t)^d; positivity) ha' hb' hf bf).trans
  have hu : 0 < 1 + t := by positivity
  have hl : 1 - t ≤ (1+t)⁻¹ := by
    rw [← one_div,le_div_iff₀ hu]
    nlinarith [sq_nonneg t]
  have hpow := one_add_mul_le_pow (show -2 ≤ (1+t)⁻¹ - 1 by linarith [inv_pos.mpr hu]) d
  rw [add_sub_cancel,inv_pow] at hpow
  change 2*(1-((1+t)^d)⁻¹) ≤ _
  calc
    _ ≤ 2*d*t := by nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg d)]
    _ = _ := by unfold t; ring

private theorem step_test_contraction (M : Model d) (R : Kernel (Point d) (Point d))
    [IsMarkovKernel R] (q : ℝ) {f g : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, |f x| ≤ 1) (bg : ∀ x, |g x| ≤ 1)
    {K : ℝ} (hfg : ∀ x, |f x - g x| ≤ K) (x : Point d) :
    |refreshStep M R q f x - refreshStep M R q g x| ≤ K := by
  have hi (u : Point d → ℝ) (h : Measurable u) (b : ∀ x, |u x| ≤ 1) :
      Integrable (fun y => if M.mass y < q then u y else u x) (R x) := by
    refine .of_bound (Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
      h measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)
    split <;> exact b _
  rw [refreshStep,refreshStep,← integral_sub (hi f hf bf) (hi g hg bg),← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le (integrable_const K) ?_) (by simp)
  filter_upwards with y
  split <;> exact hfg _

private theorem gaussian_replicate_change (M : Model d) (hm : 0 < m)
    (ha : m • 1 ≤ A) (hb : m • 1 ≤ B) (q : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) (j : ℕ) (x : Point d) :
    |refreshProduct M (List.replicate j (randomWalkKernel M (multivariateGaussian 0 A))) q f x -
      refreshProduct M (List.replicate j (randomWalkKernel M (multivariateGaussian 0 B))) q f x| ≤
        j * ((2*d/m) * ‖A-B‖) := by
  induction j generalizing x with
  | zero => simp [refreshProduct]
  | succ j ih =>
    let R (C : Matrix (Fin d) (Fin d) ℝ) := randomWalkKernel M (multivariateGaussian 0 C)
    let F (C : Matrix (Fin d) (Fin d) ℝ) := refreshProduct M (List.replicate j (R C)) q f
    have hR (C) : ∀ r ∈ List.replicate j (R C), IsMarkovKernel r := by
      intro r hr
      rw [(List.mem_replicate.mp hr).2]
      unfold R
      infer_instance
    have hF (C) : Measurable (F C) := measurable_refreshProduct M _ (hR C) q hf
    have bF (C) : ∀ y, |F C y| ≤ 1 := abs_refreshProduct_le M _ (hR C) q bf
    rw [List.replicate_succ,List.replicate_succ,Nat.cast_succ,add_mul,one_mul]
    change |refreshStep M (R A) q (F A) x - refreshStep M (R B) q (F B) x| ≤ _
    refine (abs_sub_le _ (refreshStep M (R A) q (F B) x) _).trans
      (add_le_add (step_test_contraction M (R A) q (hF A) (hF B) (bF A) (bF B) ih x) ?_)
    unfold R
    rw [refreshStep_randomWalkKernel M _ q _ (hF B) (bF B),
      refreshStep_randomWalkKernel M _ q _ (hF B) (bF B)]
    exact gaussianIntegral_lipschitz hm ha hb
      ((measurable_attemptPayoff M q (hF B)).comp measurable_prodMk_left)
      (fun z => abs_attemptPayoff_le M q (bF B) (x,z))

/-- G2T.3 under a change of the frozen covariance. The bound is uniform in
the physical cut, seed and unit bounded Borel terminal test. -/
theorem gaussianProduct_lipschitz (M : Model d) {m C : ℝ} (hm : 0 < m) (_hmC : m ≤ C) :
    ∃ K : ℝ, 0 < K ∧
      ∀ B ∈ Set.Icc (m • (1 : Matrix (Fin d) (Fin d) ℝ)) (C • (1 : Matrix (Fin d) (Fin d) ℝ)),
      ∀ B' ∈ Set.Icc (m • (1 : Matrix (Fin d) (Fin d) ℝ)) (C • (1 : Matrix (Fin d) (Fin d) ℝ)),
      ∀ q : ℝ, ∀ f : Point d → ℝ, Measurable f → (∀ x, |f x| ≤ 1) → ∀ x,
      |refreshProduct M (gaussianSchedule M B).moves q f x -
        refreshProduct M (gaussianSchedule M B').moves q f x| ≤ K * ‖B - B'‖ := by
  have hd : 0 < d := by have := M.dim; omega
  have hT := M.T_pos
  refine ⟨M.T * (2*d/m),by positivity,?_⟩
  intro B hB B' hB' q f hf bf x
  rw [gaussianSchedule_moves,gaussianSchedule_moves,mul_assoc]
  exact gaussian_replicate_change M hm hB.1 hB'.1 q hf bf M.T x

end ParticleReview
