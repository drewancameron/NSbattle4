module

public import Solution
public import MarkedPolygon

/-! # Common observation law for likelihood-weighted posterior moments

The record with index zero retains the original likelihood. Further records are
likelihood-weighted observables and use the same live leaves and physical events.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BoundedContinuousFunction

namespace NestedSampling
variable {d p : ℕ} {H : ℝ}

/-- The joint family consists of the likelihood followed by the signed marks. -/
def posteriorMark (M : Model d) (f : Fin p → Point d →ᵇ ℝ) :
    Fin (p+1) → Point d → ℝ :=
  Fin.cases M.likelihood (fun i x => M.likelihood x * f i x)

theorem continuous_posteriorMark (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (i : Fin (p+1)) : Continuous (posteriorMark M f i) := by
  have hL : Continuous M.likelihood := (((M.V_smooth.continuous.div_const 2).rpow_const
    (fun _ => Or.inr M.b_pos.le)).neg).rexp
  cases i using Fin.cases with
  | zero => exact hL
  | succ j => exact hL.mul (f j).continuous

theorem bounded_posteriorMark (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (i : Fin (p+1)) : ∃ C : ℝ, ∀ x, |posteriorMark M f i x| ≤ C := by
  have hL (x) : |M.likelihood x| ≤ 1 := (abs_of_pos (M.likelihood_pos x)).le.trans
    (M.likelihood_le_one x)
  cases i using Fin.cases with
  | zero => exact ⟨1,hL⟩
  | succ j =>
    refine ⟨‖f j‖, fun x => ?_⟩
    change |M.likelihood x * f j x| ≤ _
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hL x)).trans ((f j).norm_coe_le_norm x)

/-- Each record is the empty word at the corresponding live leaf. -/
def posteriorTests (M : Model d) (f : Fin p → Point d →ᵇ ℝ) : Tests M (p+1) (p+2) where
  base := Fin.cases (fun _ => 1) (posteriorMark M f)
  continuous_base := Fin.cases continuous_const (continuous_posteriorMark M f)
  bounded_base := Fin.cases ⟨1,fun x => by simp⟩ (bounded_posteriorMark M f)
  oneIndex := 0
  likelihoodIndex := (0 : Fin (p+1)).succ
  one_eq := rfl
  likelihood_eq := rfl
  record := posteriorMark M f
  record_span i := Submodule.subset_span ⟨i.succ,[],rfl⟩

def posteriorExpectation (M : Model d) (f : Fin p → Point d →ᵇ ℝ) (i : Fin p) : ℝ :=
  (∫ x, M.likelihood x * f i x ∂M.prior) / M.evidence

def completedPosterior (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (i : Fin p) : ℝ :=
  markedTotal M n ω k (posteriorMark M f i.succ) / total M.toSamplerData n ω k

theorem completedPosterior_denominator_pos (M : Model d)
    (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : 0 < total M.toSamplerData n ω k := by
  refine add_pos_of_nonneg_of_pos (deadSum_bounds M n ω k).1
    (mul_pos (Real.exp_pos _) (div_pos ?_ (by positivity)))
  exact Finset.sum_pos (fun _ _ => M.likelihood_pos _) Finset.univ_nonempty

/-- Keep the whole vector of centered completed sums, with evidence first. -/
def posteriorMarkErrors (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (i : Fin (p+1)) : ℝ :=
  Real.sqrt (population n) * (markedTotal M n ω k (posteriorMark M f i) -
    ∫ x, posteriorMark M f i x ∂M.prior)

/-- Gaussianity in every continuous linear direction, allowing zero variance. -/
def CenteredLinearGaussian {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure Ω) (X : Ω → E) : Prop :=
  ∀ L : E →L[ℝ] ℝ, μ.map (L ∘ X) = gaussianReal 0 (variance (L ∘ X) μ).toNNReal

theorem centeredLinearGaussian_of_paths {m l : ℕ} {M : Model d} {F : Tests M m l}
    {ν : ProbabilityMeasure (LimitPaths H (Coord m l))}
    (hg : GaussianPathLaw M F H ν)
    (hm : PathMoments M F H (fluctuation M F) ν)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : LimitPaths H (Coord m l) →L[ℝ] E) : CenteredLinearGaussian ν.toMeasure B := by
  have he (w : LimitPaths H (Coord m l)) : pathSup H (pathValue w) = ‖w‖ := by
    rw [ContinuousMap.norm_eq_iSup_norm,pathSup]
    exact iSup_congr fun t => by simp [pathValue,t.2]
  have h₂ : MemLp id 2 ν.toMeasure := by
    apply (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr
    simpa only [he,id_eq] using hm.finiteLimit 2
  intro L
  exact gaussian_path_linear_of_evaluations ν h₂
    (fun n u j a => ⟨_,(hg.2 n u j a).2⟩) (L.comp B)

abbrev PosteriorPath (p : ℕ) (H : ℝ) := LimitPaths H (Coord (p+1) (p+2))

/-- G5.53–56 projection for the entire vector, including the denominator. -/
def posteriorMarkLimit (hH : 0 ≤ H) (u : ClockInterval H) :
    PosteriorPath p H →L[ℝ] (Fin (p+1) → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousMap.evalCLM ℝ u).comp (markedProjectionPath hH i i.succ)

theorem continuous_posteriorMarkLimit (hH : 0 ≤ H) :
    Continuous (fun q : PosteriorPath p H × ClockInterval H =>
      posteriorMarkLimit hH q.2 q.1) := by
  apply continuous_pi
  intro i
  exact continuous_eval.comp (((markedProjectionPath hH i i.succ).continuous.comp
    continuous_fst).prodMk continuous_snd)

def posteriorErrors (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ × (Fin p → ℝ) :=
  (Real.sqrt (population n) * (total M.toSamplerData n ω k - M.evidence),
    fun i => Real.sqrt (population n) * (completedPosterior M f n ω k i -
      posteriorExpectation M f i))

/-- Evidence and ratio derivative evaluated on a common marked vector. -/
def posteriorJacobian (M : Model d) (f : Fin p → Point d →ᵇ ℝ) (z : ℝ) :
    (Fin (p+1) → ℝ) →L[ℝ] ℝ × (Fin p → ℝ) :=
  (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.pi fun i =>
    z • (ContinuousLinearMap.proj i.succ -
      posteriorExpectation M f i • ContinuousLinearMap.proj 0))

theorem continuous_posteriorJacobian (M : Model d) (f : Fin p → Point d →ᵇ ℝ) :
    Continuous (fun q : (Fin (p+1) → ℝ) × ℝ => posteriorJacobian M f q.2 q.1) := by
  apply Continuous.prodMk
  · exact (continuous_apply _).comp continuous_fst
  · apply continuous_pi
    intro i
    change Continuous (fun q : (Fin (p+1) → ℝ) × ℝ =>
      q.2 * (q.1 i.succ - posteriorExpectation M f i * q.1 0))
    fun_prop

/-- The exact ratio identity uses the observed reciprocal without clipping. -/
theorem posteriorErrors_eq_jacobian (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    posteriorErrors M f n ω k = posteriorJacobian M f (total M.toSamplerData n ω k)⁻¹
      (posteriorMarkErrors M f n ω k) := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have ht := completedPosterior_denominator_pos M n ω k
  refine Prod.ext rfl (funext fun i => ?_)
  let A := markedTotal M n ω k (posteriorMark M f i.succ)
  let a := ∫ x, M.likelihood x * f i x ∂M.prior
  let Z := total M.toSamplerData n ω k
  change Real.sqrt (population n) * (A / Z - a / M.evidence) =
    Z⁻¹ * (Real.sqrt (population n) * (A-a) -
      a / M.evidence * (Real.sqrt (population n) * (Z - M.evidence)))
  have : 0 < Z := ht
  field_simp
  ring

def posteriorLimit (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (hH : 0 ≤ H) (u : ClockInterval H) :
    PosteriorPath p H →L[ℝ] ℝ × (Fin p → ℝ) :=
  (posteriorJacobian M f M.evidence⁻¹).comp (posteriorMarkLimit hH u)

theorem measurable_posteriorMarkErrors (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (n : ℕ) (K : Noise M.toSamplerData n → ℕ) (hK : Measurable K) :
    Measurable (fun ω => posteriorMarkErrors M f n ω (K ω)) := by
  apply Measurable.of_eval
  intro i
  exact (((measurable_from_prod_countable_left (f := fun q : Noise M.toSamplerData n × ℕ =>
    markedTotal M n q.1 q.2 (posteriorMark M f i))
    (fun j => measurable_markedTotal M n j (continuous_posteriorMark M f i).measurable)).comp
    (measurable_id.prodMk hK)).sub_const _).const_mul _

theorem completedPosterior_constant (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (i : Fin p) {c : ℝ}
    (hc : ∀ x, f i x = c) : completedPosterior M f n ω k i = c := by
  have he : posteriorMark M f i.succ = fun x => M.likelihood x * c :=
    funext fun x => congrArg (M.likelihood x * ·) (hc x)
  rw [completedPosterior, he, div_eq_iff (completedPosterior_denominator_pos M n ω k).ne']
  simp only [markedTotal, markedDeadSum, total, deadSum, liveRemainder, liveMean,
    show M.toSamplerData.likelihood = M.likelihood by rfl, ← mul_assoc, ← Finset.sum_mul]
  ring

/-- The approximation is simultaneous in the event time, mark and outcome. -/
theorem posteriorMarkErrors_uniform (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (hH : 0 ≤ H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ω (s : ClockInterval H),
      ‖posteriorMarkErrors M f n ω (completed n s) - posteriorMarkLimit hH s
        (polygonPath (by omega : 0 < n+2) H (fluctuation M (posteriorTests M f) n ω))‖ < ε := by
  have hi (i : Fin (p+1)) : ∀ᶠ n in atTop, ∀ ω (s : ClockInterval H),
      |posteriorMarkErrors M f n ω (completed n s) i - posteriorMarkLimit hH s
        (polygonPath (by omega : 0 < n+2) H (fluctuation M (posteriorTests M f) n ω)) i| < ε := by
    obtain ⟨C,hC⟩ := bounded_posteriorMark M f i
    have hl := tendsto_quadrature_error_bound.const_mul ((7+8*H)*C)
    rw [mul_zero] at hl
    filter_upwards [hl.eventually_lt_const hε] with n hn
    intro ω s
    apply (markedProjection_polygon_le M (posteriorTests M f) hH n ω i i.succ rfl hC s).trans_lt
    simpa only [div_eq_mul_inv, one_mul] using hn
  filter_upwards [eventually_all.mpr hi] with n hn
  intro ω s
  apply (pi_norm_lt_iff hε).mpr
  exact fun i => hn i ω s

/-- At horizon zero the ratio is the self-normalized weighted mean of the
original independent prior draws. -/
theorem completedPosterior_zero (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) (i : Fin p) :
    completedPosterior M f n ω (completed n 0) i =
      (∑ j, M.likelihood (ω.1 j) * f i (ω.1 j)) / (∑ j, M.likelihood (ω.1 j)) := by
  rw [completedPosterior, show completed n 0 = 0 by simp [completed],
    markedTotal_zero, total_zero, liveMean, liveMean,
    div_div_div_cancel_right₀ (by positivity : (n+2 : ℝ) ≠ 0)]
  rfl

theorem posteriorErrors_constant (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (i : Fin p) {c : ℝ}
    (hc : ∀ x, f i x = c) : (posteriorErrors M f n ω k).2 i = 0 := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have he : posteriorExpectation M f i = c := by
    simp only [posteriorExpectation, hc, integral_mul_const]
    exact (div_eq_iff hz.ne').mpr (mul_comm M.evidence c)
  simp only [posteriorErrors, completedPosterior_constant M f n ω k i hc, he, sub_self, mul_zero]

theorem posteriorErrors_duplicate (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (i j : Fin p)
    (hij : f i = f j) : (posteriorErrors M f n ω k).2 i = (posteriorErrors M f n ω k).2 j := by
  have he : posteriorMark M f i.succ = posteriorMark M f j.succ :=
    congrArg (fun g : Point d →ᵇ ℝ => fun x => M.likelihood x * g x) hij
  simp only [posteriorErrors, completedPosterior, he, posteriorExpectation, hij]

end NestedSampling
