module

public import RecordComparisonIteration
public import RecordGaussianTransfer
public import SimplexL2

/-! # Fixed-time comparison by iterated residuals (G2T.56–59) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace NestedSampling
variable {d : ℕ}

/-- G2T.56: one constant on a horizon, for each deterministic bounded physical
Borel test, before fixing a row or an evaluation time. -/
def RecordCoordinateBound (M : Model d) (H K : ℝ) : Prop :=
  ∀ (n : ℕ) (t : ℝ), t ∈ Icc 0 H → ∀ (g : Point d → ℝ), Measurable g →
    ∀ (C : ℝ), (∀ x, |g x| ≤ C) →
    lpNorm (fun ω => centeredRecord M n ω t g) 2 (runLaw M.toSamplerData n) ≤ K*C

/-- The two residual hypotheses of G2T.57 at one specified terminal pair.
Each positive depth is fixed before taking the limit in the population size. -/
def RecordResidualLimits (M : Model d) (t : ℝ) (f : Point d → ℝ) : Prop :=
  Tendsto (fun n => lpNorm (fun ω => recordComparisonResidual M n ω t f) 2
    (runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
  ∀ k : ℕ, Tendsto (fun n => ∫ u in timeSimplex (k+1) 0 t,
    lpNorm (fun ω => recordComparisonResidual M n ω (u 0) (orderedResponse M u f))
      2 (runLaw M.toSamplerData n)) atTop (𝓝 0)

/-- At every row the simplex integral in G2T.57 integrates genuine, integrable
section norms, even before imposing the limiting residual estimates. -/
theorem integrableOn_ordered_recordComparisonResidual_lpNorm (M : Model d) (n k : ℕ)
    {H t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    IntegrableOn (fun u : Fin (k+1) → ℝ => lpNorm (fun ω =>
      recordComparisonResidual M n ω (u 0) (orderedResponse M u f)) 2 (runLaw M.toSamplerData n))
      (timeSimplex (k+1) 0 t) := by
  obtain ⟨hm,B,hB⟩ := ordered_recordComparisonResidual_regular M n (k+1) ht hf hb
  exact integrableOn_lpNorm_two_section volume (runLaw M.toSamplerData n)
    (measurableSet_timeSimplex _ _ _) (timeSimplex_volume_lt_top _ _ _)
    (orderedRecordCoordinate M (recordComparisonResidual M n) t f) hm hB

private theorem simplexIntegral_memLp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {k : ℕ} {t : ℝ} {F : (Fin k → ℝ) → Ω → ℝ}
    (hF : BoundedSimplexFamily t F) :
    MemLp (fun ω => ∫ u in timeSimplex k 0 t, F u ω) 2 μ := by
  obtain ⟨hm,B,hb⟩ := hF
  let U := timeSimplex k 0 t
  let ν := volume.comap (Subtype.val : U → (Fin k → ℝ))
  have hU := measurableSet_timeSimplex k 0 t
  have : IsFiniteMeasure ν := ⟨by simpa [ν, U, comap_subtype_coe_apply hU] using (timeSimplex_volume_lt_top k 0 t)⟩
  have hmeas := (hm.stronglyMeasurable.integral_prod_left' (μ := ν)).measurable
  have hid (ω : Ω) : (∫ u : U, F u.val ω ∂ν) = ∫ u in U, F u ω :=
    integral_subtype_comap (μ := volume) hU (fun u => F u ω)
  simp_rw [hid] at hmeas
  exact .of_bound hmeas.aestronglyMeasurable _ (ae_of_all _ fun ω =>
    norm_setIntegral_le_of_norm_le_const (timeSimplex_volume_lt_top k 0 t) (fun u hu => hb u hu ω))

private theorem simplexIntegral_norm_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {k : ℕ} {t : ℝ} {F : (Fin k → ℝ) → Ω → ℝ}
    (hF : BoundedSimplexFamily t F) :
    lpNorm (fun ω => ∫ u in timeSimplex k 0 t, F u ω) 2 μ ≤
      ∫ u in timeSimplex k 0 t, lpNorm (F u) 2 μ := by
  obtain ⟨hm,B,hb⟩ := hF
  exact lpNorm_setIntegral_le_setIntegral_lpNorm volume μ (measurableSet_timeSimplex _ _ _)
    (timeSimplex_volume_lt_top _ _ _) F hm hb

/-- G2T.58 under the bounded-Borel coordinate estimate. The integrand is the
actual discrepancy on the common row and contains the complete ordered test. -/
theorem lpNorm_comparison_remainder_le (M : Model d) {H K : ℝ} (hK : 0 ≤ K)
    (hcoord : RecordCoordinateBound M H K) {t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) (n k : ℕ) :
    lpNorm (fun ω => comparisonSimplexIntegral M (recordComparisonError M n ω) t f k) 2
      (runLaw M.toSamplerData n) ≤
        ((K + Real.sqrt (1+H)*Real.exp (2*H))*C) * ((2*t)^k / k.factorial) := by
  let μ := runLaw M.toSamplerData n
  let E := orderedRecordCoordinate (k := k) M (recordComparisonError M n) t f
  let B := 2^k*C
  let Y := Real.sqrt (1+H)*Real.exp (2*H)
  have hC := (abs_nonneg _).trans (hb 0)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hH := ht.1.trans ht.2
  apply (simplexIntegral_norm_le μ (ordered_recordComparisonError_regular M n k ht hf hb)).trans
  have hbound (u : Fin k → ℝ) (hu : u ∈ timeSimplex k 0 t) : ‖lpNorm (E u) 2 μ‖ ≤ (K+Y)*B := by
    let g := orderedResponse M u f
    let v := comparisonTime t u
    have hv := comparisonTime_mem ht hu
    have bg : ∀ x, |g x| ≤ B := abs_orderedResponse_le_of_surface_unit M (surface_unit_of_model M) le_rfl hu hb
    obtain ⟨m,hm⟩ := M.minimum_zero
    have hgm := measurable_orderedResponse_of_angular M hm (fun a h _ _ => M.tau_eq_massAngularTrace hm a h)
      (u := fun _ : Unit => u) (fun _ => measurable_const) (fun _ i => (hu.2 i).1) hf hb
    have hg : Measurable g := hgm.comp ((measurable_const (a := ())).prodMk measurable_id)
    have hXi : MemLp (fun ω => centeredRecord M n ω v g) 2 μ := .of_bound
      (((measurable_recordAt M n v hg).sub_const _).const_mul _).aestronglyMeasurable _
      (ae_of_all _ fun ω => abs_centeredRecord_le M n ω hv.1 hg bg)
    have hmY : Measurable (backwardNoise M v g n) :=
      measurable_backwardNoise_param M n measurable_id measurable_const (f := fun _ => g)
        (hg.comp measurable_snd) (fun _ => bg)
    have hsquare := integral_backwardNoise_sq_le M hv hg bg n
    rw [← lpNorm_two_sq_eq_integral_sq μ hmY] at hsquare
    have heq : (Y*B)^2 = (1+H)*Real.exp (4*H)*B^2 := by
      dsimp [Y]
      rw [show 4*H = 2*H + 2*H by ring, Real.exp_add, mul_pow, mul_pow,
        Real.sq_sqrt (by linarith : 0 ≤ 1+H)]
      ring
    have hy : lpNorm (backwardNoise M v g n) 2 μ ≤ Y*B :=
      (sq_le_sq₀ lpNorm_nonneg (mul_nonneg hY hB)).mp (hsquare.trans_eq heq.symm)
    rw [Real.norm_of_nonneg lpNorm_nonneg]
    exact (lpNorm_sub_le (g := backwardNoise M v g n) hXi (by norm_num)).trans
      ((add_le_add (hcoord n v hv g hg B bg) hy).trans_eq (by ring))
  apply (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const (timeSimplex_volume_lt_top k 0 t)
    hbound).trans ?_)
  have hvol := timeSimplex_real_volume_le k ht.1
  rw [sub_zero] at hvol
  apply (mul_le_mul_of_nonneg_left hvol (mul_nonneg (add_nonneg hK hY) hB)).trans_eq
  dsimp [B,Y]
  rw [mul_pow]
  ring

/-- G2T.59 conditional on exactly the coordinate and residual estimates. At each
fixed depth the finitely many residuals vanish as N grows. The depth is then
sent to infinity using the uniform factorial bound on the remaining error. -/
theorem recordComparisonError_tendsto_of_residuals (M : Model d) {H K : ℝ} (hK : 0 ≤ K)
    (hcoord : RecordCoordinateBound M H K) {t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hres : RecordResidualLimits M t f) :
    Tendsto (fun n => lpNorm (fun ω => recordComparisonError M n ω t f) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
  let μ := runLaw M.toSamplerData
  let R (n j : ℕ) (ω : Noise M.toSamplerData n) :=
    comparisonSimplexIntegral M (recordComparisonResidual M n ω) t f j
  let E (n j : ℕ) (ω : Noise M.toSamplerData n) :=
    comparisonSimplexIntegral M (recordComparisonError M n ω) t f j
  let b (j : ℕ) := ((K + Real.sqrt (1+H)*Real.exp (2*H))*C) * ((2*t)^j/j.factorial)
  have hdepth : Tendsto b atTop (𝓝 0) := by
    simpa [b] using (Real.summable_pow_div_factorial (2*t)).tendsto_atTop_zero.const_mul
      ((K + Real.sqrt (1+H)*Real.exp (2*H))*C)
  have hR (n j) : MemLp (R n j) 2 (μ n) := simplexIntegral_memLp (μ n)
    (ordered_recordComparisonResidual_regular M n j ht hf hb)
  have hlim (j : ℕ) : Tendsto (fun n => lpNorm (R n j) 2 (μ n)) atTop (𝓝 0) := by
    cases j with
    | zero => simpa [R, μ, comparisonSimplexIntegral_zero] using hres.1
    | succ j =>
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hres.2 j)
        (fun _ => lpNorm_nonneg)
      intro n
      exact simplexIntegral_norm_le (μ n) (ordered_recordComparisonResidual_regular M n (j+1) ht hf hb)
  have hbound (n k : ℕ) : lpNorm (fun ω => recordComparisonError M n ω t f) 2 (μ n) ≤
      (∑ j ∈ Finset.range k, lpNorm (R n j) 2 (μ n)) + b k := by
    have hsplit : (fun ω => recordComparisonError M n ω t f) = (∑ j ∈ Finset.range k, R n j) + E n k := by
      funext ω
      simpa [R,E] using recordComparisonError_finite_expansion M n ω ht.1 hf hb k
    rw [hsplit]
    exact (lpNorm_add_le (memLp_finsetSum' _ fun j _ => hR n j) (by norm_num)).trans
      (add_le_add (lpNorm_sum_le (fun j _ => hR n j) (by norm_num))
        (lpNorm_comparison_remainder_le M hK hcoord ht hf hb n k))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,hk⟩ := (hdepth.eventually_lt_const (half_pos hε)).exists
  have hsum : Tendsto (fun n => ∑ j ∈ Finset.range k, lpNorm (R n j) 2 (μ n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range k) (fun j _ => hlim j)
  filter_upwards [hsum.eventually_lt_const (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg lpNorm_nonneg]
  linarith [hbound n k]

/-- The resulting joint fixed-record law on any specified finite list, conditional
on G2T.56 and G2T.57 at its terminal pairs. -/
theorem centeredRecord_vector_clt_of_residuals (M : Model d) {H K : ℝ} (hH : 0 ≤ H)
    (hK : 0 ≤ K) (hcoord : RecordCoordinateBound M H K)
    {p : ℕ} (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C)
    (hres : ∀ i, RecordResidualLimits M (t i) (f i)) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => centeredRecord M n ω (t i) (f i)))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (xiCovMatrix M t f)) := by
  apply centeredRecord_vector_clt_of_comparison M hH t f hf bf
  intro i
  obtain ⟨C,hC⟩ := bf i
  exact recordComparisonError_tendsto_of_residuals M hK hcoord (t i).2 (hf i) hC (hres i)

end NestedSampling
