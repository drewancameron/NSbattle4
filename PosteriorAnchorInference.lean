module

public import PosteriorStudentization
public import PosteriorCLT
public import MarkedAnchorInference
public import Mathlib.Analysis.Matrix.Normed

/-! # Shared-anchor inference for weighted posterior contrasts -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BoundedContinuousFunction Matrix

namespace NestedSampling
variable {d p : ℕ} {H : ℝ}

/-- The empirical derivative of the ratio map, with evidence in column zero. -/
def posteriorRatioMatrix (z : ℝ) (θ : Fin p → ℝ) : Matrix (Fin p) (Fin (p+1)) ℝ :=
  fun i k => z⁻¹ * ((if k = i.succ then 1 else 0) - θ i * (if k = 0 then 1 else 0))

theorem posteriorRatioCov_eq_mul (z : ℝ) (θ : Fin p → ℝ)
    (C : Matrix (Fin (p+1)) (Fin (p+1)) ℝ) :
    posteriorRatioCov z θ C = posteriorRatioMatrix z θ * C * (posteriorRatioMatrix z θ)ᴴ := by
  let J := posteriorRatioMatrix z θ
  have he (i k) : (J*C) i k = z⁻¹ * (C i.succ k - θ i * C 0 k) := by
    simp [Matrix.mul_apply,J,posteriorRatioMatrix,mul_assoc,sub_mul,mul_sub,Finset.sum_sub_distrib]
  ext i j
  change _ = (J*C*Jᴴ) i j
  rw [Matrix.mul_apply]
  simp only [he,Matrix.conjTranspose_apply,star_trivial]
  simp [J,posteriorRatioMatrix,mul_sub,Finset.sum_sub_distrib,posteriorRatioCov]
  ring

def subsampledPosteriorCov (M : Model d) (B : AnchorBudget) (f : Fin p → Point d →ᵇ ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  fittedPosteriorCov M f n ω k (subsampledMarkedCov M B (posteriorMark M f) n k ω.1)

theorem subsampledPosteriorCov_posSemidef (M : Model d) (B : AnchorBudget)
    (f : Fin p → Point d →ᵇ ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    (subsampledPosteriorCov M B f n ω k).PosSemidef := by
  rw [subsampledPosteriorCov,fittedPosteriorCov,posteriorRatioCov_eq_mul]
  exact (markedAnchorCov_posSemidef M _ _ _).mul_mul_conjTranspose_same _

/-- The denominator uses the physical population, even for a smaller fit. -/
def posteriorStandardError (M : Model d) (B : AnchorBudget) (f : Fin p → Point d →ᵇ ℝ)
    (a : Fin p → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  Real.sqrt (posteriorContrastVariance a (subsampledPosteriorCov M B f n ω k)) /
    Real.sqrt (population n)

def posteriorPivot (M : Model d) (B : AnchorBudget) (f : Fin p → Point d →ᵇ ℝ)
    (a : Fin p → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  (∑ i, a i * (completedPosterior M f n ω k i - posteriorExpectation M f i)) /
    posteriorStandardError M B f a n ω k

theorem posteriorPivot_eq (M : Model d) (B : AnchorBudget) (f : Fin p → Point d →ᵇ ℝ)
    (a : Fin p → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    posteriorPivot M B f a n ω k =
      posteriorContrast a (posteriorErrors M f n ω k) /
        Real.sqrt (posteriorContrastVariance a (subsampledPosteriorCov M B f n ω k)) := by
  rw [posteriorPivot,posteriorStandardError,div_div_eq_mul_div,posteriorContrast_apply,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [posteriorErrors]
  ring

/-- The evidence–ratio block of the joint covariance. The numerator and
evidence are measured on the same path at the same physical time. -/
theorem covariance_evidence_posteriorLimit (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (hH : 0 ≤ H) {ν : ProbabilityMeasure (PosteriorPath p H)}
    (hg : GaussianPathLaw M (posteriorTests M f) H ν)
    (hm : PathMoments M (posteriorTests M f) H (fluctuation M (posteriorTests M f)) ν)
    (t : ClockInterval H) (j : Fin p) :
    covariance (fun w => (posteriorLimit M f hH t w).1)
      (fun w => (posteriorLimit M f hH t w).2 j) ν.toMeasure =
      M.evidence⁻¹ * (posteriorMarkCov M f t 0 j.succ -
        posteriorExpectation M f j * posteriorMarkCov M f t 0 0) := by
  let X (k : Fin (p+1)) (w : PosteriorPath p H) := posteriorMarkLimit hH t w k
  have hx (k) : MemLp (X k) 2 ν.toMeasure :=
    (posteriorPath_memLp hm).continuousLinearMap_comp
      ((ContinuousLinearMap.proj k).comp (posteriorMarkLimit hH t))
  have hc (a b) : covariance (X a) (X b) ν.toMeasure = posteriorMarkCov M f t a b :=
    covariance_posteriorMarkLimit M f hH hg hm t t a b
  change covariance (X 0) (fun w => M.evidence⁻¹ *
    (X j.succ w - posteriorExpectation M f j * X 0 w)) ν.toMeasure = _
  rw [covariance_const_mul_right,covariance_fun_sub_right (hx _) (hx _) ((hx 0).const_mul _),
    covariance_const_mul_right,hc,hc]

private theorem posterior_fixed_clock (M : Model d) (hH : 0 ≤ H) (e : ℝ) (he : 0 < e) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {_ω | e ≤ |(completed n H:ℝ)/population n - H|}) atTop (𝓝 0) := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  apply tendsto_const_nhds.congr'
  filter_upwards [(Tendsto.const_div_atTop hN (1:ℝ)).eventually_lt_const he] with n hn
  have hr := completed_time_rounding n hH
  have hgood : |(completed n H:ℝ)/population n-H| < e := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr.1.2)]
    exact hr.2.trans_lt hn
  simp [hgood.not_ge]

private theorem posterior_pivot_of_cov (M : Model d) (B : AnchorBudget) (f : Fin p → Point d →ᵇ ℝ)
    {hH : 0 ≤ H} {t : ClockInterval H} {ν : ProbabilityMeasure (PosteriorPath p H)}
    (K : (n : ℕ) → Noise M.toSamplerData n → ℕ)
    (hg : GaussianPathLaw M (posteriorTests M f) H ν)
    (hm : PathMoments M (posteriorTests M f) H (fluctuation M (posteriorTests M f)) ν)
    (hw : TendstoInDistribution (fun n ω => posteriorErrors M f n ω (K n ω)) atTop
      (posteriorLimit M f hH t) (runLaw M.toSamplerData) ν.toMeasure)
    (hc : ∀ i j, PosteriorConsistent M
      (fun n ω => subsampledPosteriorCov M B f n ω (K n ω) i j) (posteriorCov M f t i j))
    (a : Fin p → ℝ) (ha : 0 < posteriorContrastVariance a (posteriorCov M f t)) :
    TendstoInDistribution (fun n ω => posteriorPivot M B f a n ω (K n ω)) atTop id
      (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  simp_rw [posteriorPivot_eq]
  exact posteriorContrast_standardNormal (C := fun n ω => subsampledPosteriorCov M B f n ω (K n ω))
    hg hm hw hc a ha

private theorem measurable_anchor_random {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (X : Ω → A) (K : Ω → ℕ) (f : ℕ → A → ℝ)
    (hX : Measurable X) (hK : Measurable K) (hf : ∀ j, Measurable (f j)) :
    Measurable (fun ω => f (K ω) (X ω)) :=
  (measurable_from_prod_countable_left (f := fun q : A × ℕ => f q.2 q.1) hf).comp (hX.prodMk hK)

private theorem anchorPosteriorCov_at_clock (M : Model d) (B : AnchorBudget)
    (f : Fin p → Point d →ᵇ ℝ) {hH : 0 ≤ H} {t : ClockInterval H}
    {ν : ProbabilityMeasure (PosteriorPath p H)} (K : (n : ℕ) → Noise M.toSamplerData n → ℕ)
    (hm : ∀ n, Measurable (K n))
    (hK : ∀ e : ℝ, 0 < e → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | e ≤ |(K n ω:ℝ)/population n - (t:ℝ)|}) atTop (𝓝 0))
    (hw : TendstoInDistribution (fun n ω => posteriorErrors M f n ω (K n ω)) atTop
      (posteriorLimit M f hH t) (runLaw M.toSamplerData) ν.toMeasure)
    (i j : Fin p) : PosteriorConsistent M
      (fun n ω => subsampledPosteriorCov M B f n ω (K n ω) i j) (posteriorCov M f t i j) := by
  refine fittedPosteriorCov_consistent (M := M) (K := K) (f := f) (ν := ν) (t := t) (hH := hH) (C := fun n ω =>
    subsampledMarkedCov M B (posteriorMark M f) n (K n ω) ω.1) hm hw ?_ i j
  intro a b
  refine ⟨fun n => ?_,subsampledMarkedCov_consistent M B _ (posteriorMark_bb M f)
    K t.2.1 hK a b⟩
  have hfit (n k) := measurable_subsampledMarkedCov M B (posteriorMark M f)
    (fun u => (continuous_posteriorMark M f u).measurable) n k a b
  exact measurable_anchor_random (Ω := Noise M.toSamplerData n) (A := Label n → Point d)
    Prod.fst (K n) (fun k X => subsampledMarkedCov M B (posteriorMark M f) n k X a b)
    measurable_fst (hm n) (hfit n)

theorem subsampledCompletedPosteriorCov_consistent (M : Model d) (B : AnchorBudget)
    (f : Fin p → Point d →ᵇ ℝ) (hH : 0 ≤ H) (i j : Fin p) :
    PosteriorConsistent M (fun n ω => subsampledPosteriorCov M B f n ω (completed n H) i j)
      (posteriorCov M f H i j) := by
  obtain ⟨ν,_,_,_,hw⟩ := completedPosterior_clt M f hH
  exact anchorPosteriorCov_at_clock M B f (ν := ν) (hH := hH) (t := ⟨H,hH,le_rfl⟩) (fun n _ => completed n H)
    (fun _ => measurable_const) (posterior_fixed_clock M hH) hw i j

theorem subsampledReportedPosteriorCov_consistent (M : Model d) (B : AnchorBudget)
    (f : Fin p → Point d →ᵇ ℝ) {δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t) (i j : Fin p) :
    PosteriorConsistent M (fun n ω => subsampledPosteriorCov M B f n ω
      (stopIndex M.toSamplerData n ω δ) i j) (posteriorCov M f t i j) := by
  obtain ⟨ν,_,_,_,hw⟩ := reportedPosterior_clt M f hδ ht heq (lt_add_one t)
  exact anchorPosteriorCov_at_clock M B f (ν := ν) (hH := (ht.trans (lt_add_one t)).le)
    (t := ⟨t,ht.le,(lt_add_one t).le⟩) (fun n ω => stopIndex M.toSamplerData n ω δ)
    (fun n => measurable_stopIndex _ n δ) (fun _ => stopIndexLLN M hδ ht heq)
    (hw.continuous_comp continuous_snd) i j

theorem subsampledCompletedPosterior_standardNormal (M : Model d) (B : AnchorBudget)
    (f : Fin p → Point d →ᵇ ℝ) (hH : 0 ≤ H)
    (a : Fin p → ℝ) (ha : 0 < posteriorContrastVariance a (posteriorCov M f H)) :
    TendstoInDistribution (fun n ω => posteriorPivot M B f a n ω (completed n H)) atTop id
      (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  obtain ⟨_,hg,hm,_,hw⟩ := completedPosterior_clt M f hH
  exact posterior_pivot_of_cov M B f (fun n _ => completed n H) hg hm hw
    (subsampledCompletedPosteriorCov_consistent M B f hH) a ha

theorem subsampledReportedPosterior_standardNormal (M : Model d) (B : AnchorBudget)
    (f : Fin p → Point d →ᵇ ℝ) {δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t)
    (a : Fin p → ℝ) (ha : 0 < posteriorContrastVariance a (posteriorCov M f t)) :
    TendstoInDistribution (fun n ω => posteriorPivot M B f a n ω (stopIndex M.toSamplerData n ω δ))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  obtain ⟨_,hg,hm,_,hw⟩ := reportedPosterior_clt M f hδ ht heq (lt_add_one t)
  exact posterior_pivot_of_cov M B f (hH := (ht.trans (lt_add_one t)).le)
    (t := ⟨t,ht.le,(lt_add_one t).le⟩) (fun n ω => stopIndex M.toSamplerData n ω δ)
    hg hm (hw.continuous_comp continuous_snd)
    (subsampledReportedPosteriorCov_consistent M B f hδ ht heq) a ha

/-- Estimated covariance of the unscaled posterior vector. The physical
population supplies the divisor for every choice of anchor budget. -/
def subsampledPosteriorCovEstimate (M : Model d) (B : AnchorBudget)
    (f : Fin p → Point d →ᵇ ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (population n)⁻¹ • subsampledPosteriorCov M B f n ω k

theorem population_smul_subsampledPosteriorCovEstimate (M : Model d) (B : AnchorBudget)
    (f : Fin p → Point d →ᵇ ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    population n • subsampledPosteriorCovEstimate M B f n ω k =
      subsampledPosteriorCov M B f n ω k := by
  rw [subsampledPosteriorCovEstimate,smul_smul,mul_inv_cancel₀ (by unfold population; positivity),one_smul]

open scoped Matrix.Norms.Elementwise

private theorem posteriorCov_norm_consistent {M : Model d}
    {C : (n : ℕ) → Noise M.toSamplerData n → Matrix (Fin p) (Fin p) ℝ}
    {V : Matrix (Fin p) (Fin p) ℝ}
    (hc : ∀ i j, PosteriorConsistent M (fun n ω => C n ω i j) (V i j))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ ‖C n ω - V‖}) atTop (𝓝 0) := by
  let bad (n : ℕ) (q : Fin p × Fin p) :=
    {ω | ε ≤ |C n ω q.1 q.2 - V q.1 q.2|}
  have hb (q : Fin p × Fin p) (_ : q ∈ Finset.univ) :
      Tendsto (fun n => runLaw M.toSamplerData n (bad n q)) atTop (𝓝 0) :=
    (hc q.1 q.2).tends ε hε
  have hs := tendsto_finsetSum Finset.univ hb
  simp only [Finset.sum_const_zero] at hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => bot_le)
  intro n
  refine le_trans (measure_mono ?_) (measure_biUnion_finset_le Finset.univ (bad n))
  intro ω hω
  by_contra hn
  change ε ≤ ‖C n ω - V‖ at hω
  apply (not_lt_of_ge hω)
  apply (Matrix.norm_lt_iff hε).mpr
  intro i j
  rw [Real.norm_eq_abs]
  exact lt_of_not_ge fun h => hn (mem_iUnion₂.mpr ⟨(i,j), Finset.mem_univ _,h⟩)

/-- The entire root-scale fitted matrix converges in the maximum entry
norm, including the empty family of observables. -/
theorem subsampledCompletedPosteriorCov_norm_consistent (M : Model d) (B : AnchorBudget)
    (f : Fin p → Point d →ᵇ ℝ) (hH : 0 ≤ H) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤
      ‖subsampledPosteriorCov M B f n ω (completed n H) - posteriorCov M f H‖}) atTop (𝓝 0) :=
  posteriorCov_norm_consistent (C := fun n ω => subsampledPosteriorCov M B f n ω (completed n H))
    (subsampledCompletedPosteriorCov_consistent M B f hH) ε hε

/-- The same maximum entry norm convergence holds at the uncapped first strict hit. -/
theorem subsampledReportedPosteriorCov_norm_consistent (M : Model d) (B : AnchorBudget)
    (f : Fin p → Point d →ᵇ ℝ) {δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤
      ‖subsampledPosteriorCov M B f n ω (stopIndex M.toSamplerData n ω δ) -
        posteriorCov M f t‖}) atTop (𝓝 0) :=
  posteriorCov_norm_consistent (C := fun n ω =>
    subsampledPosteriorCov M B f n ω (stopIndex M.toSamplerData n ω δ))
    (subsampledReportedPosteriorCov_consistent M B f hδ ht heq) ε hε

end NestedSampling
