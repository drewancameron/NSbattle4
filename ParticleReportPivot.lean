module

public import ParticleCovariance
public import PosteriorStudentization
import all InitialPathCLT

/-! # Scalar contrasts of reports with a joint Gaussian limit

G2 only needs a positive variance on the chosen contrast. The fitted
covariance may be computed on the same run and can be indefinite on a
finite row. The pivot is zero on nonpositive fitted variance.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

theorem statistic_consistent (hrev : S.Reversible) (hH : 0 ≤ H) (q : Report d H) :
    PosteriorConsistent M (statistic S q) (target M q) := by
  let Q : Fin 1 → Report d H := fun _ => q
  have h := (jointCLT S hrev hH Q).2.1.continuous_comp
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  refine PosteriorConsistent.of_clt (μ := multivariateGaussian 0 (reportCov S Q))
    (W := EuclideanSpace.proj 0) ?_ ?_
  · intro n
    have hN : 0 < population n := by unfold population; positivity
    have he : statistic S q n = fun ω =>
        (Real.sqrt (population n))⁻¹ * reportValue S q n ω + target M q := by
      funext ω
      rw [reportValue_eq,inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hN).ne',sub_add_cancel]
    rw [he]
    exact ((measurable_reportValue S q n).const_mul _).add_const _
  · simp_rw [← reportValue_eq S q]
    exact h

/-- Apply the normalisation on the original scale. The division is zero when
the fitted variance is nonpositive, including any finite-row degeneracy. -/
def reportPivot (Q : Fin p → Report d H) (a : Fin p → ℝ)
    (C : (n : ℕ) → Noise M.toSamplerData n → Matrix (Fin p) (Fin p) ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) :=
  (∑ i, a i * (statistic S (Q i) n ω - target M (Q i))) /
    (Real.sqrt (posteriorContrastVariance a (C n ω)) / Real.sqrt (population n))

theorem reportPivot_nonpositive (Q : Fin p → Report d H) (a : Fin p → ℝ)
    (C : (n : ℕ) → Noise M.toSamplerData n → Matrix (Fin p) (Fin p) ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) (hv : posteriorContrastVariance a (C n ω) ≤ 0) :
    reportPivot S Q a C n ω = 0 := by
  simp [reportPivot,Real.sqrt_eq_zero_of_nonpos hv]

theorem reportPivot_standardNormal (hrev : S.Reversible) (hH : 0 ≤ H) (Q : Fin p → Report d H)
    {C : (n : ℕ) → Noise M.toSamplerData n → Matrix (Fin p) (Fin p) ℝ}
    (hc : ∀ i j, PosteriorConsistent M (fun n ω => C n ω i j) (reportCov S Q i j))
    (a : Fin p → ℝ) (ha : 0 < posteriorContrastVariance a (reportCov S Q)) :
    TendstoInDistribution (reportPivot S Q a C) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 1) := by
  have hv := posteriorContrastVariance_consistent a hc
  obtain ⟨hs,hw,_⟩ := jointCLT S hrev hH Q
  let L := fun x : EuclideanSpace ℝ (Fin p) => ∑ i, a i * x i
  have hl : (multivariateGaussian 0 (reportCov S Q)).map L =
      gaussianReal 0 (posteriorContrastVariance a (reportCov S Q)).toNNReal := by
    simpa only [id_eq,posteriorContrastVariance,L,mul_assoc] using
      (gaussian_initial_linear_form hs id a).2
  have hL : Continuous L := by
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (EuclideanSpace.proj i).continuous
  have ht := hw.continuous_comp hL
  have he : reportPivot S Q a C = fun n ω =>
      L (WithLp.toLp 2 (fun i => reportValue S (Q i) n ω)) /
        Real.sqrt (posteriorContrastVariance a (C n ω)) := by
    funext n ω
    simp only [reportPivot,L,reportValue_eq,div_div_eq_mul_div,Finset.sum_mul]
    apply congrArg (· / _)
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  apply studentized_gaussian_rows ha _ hv.meas hv.tends
  refine ⟨ht.forall_aemeasurable,aemeasurable_id,?_⟩
  convert! ht.tendsto using 2
  simp [hl]

/-- Unscaled signed contrast of the observed reports. -/
def reportContrast (Q : Fin p → Report d H) (a : Fin p → ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) := ∑ i, a i * statistic S (Q i) n ω

/-- The actual contrast variance, multiplied by the physical population,
has the same limit as the contrast of any consistent covariance fit. -/
theorem reportContrast_variance (hrev : S.Reversible) (Q : Fin p → Report d H)
    (a : Fin p → ℝ) :
    Tendsto (fun n => population n * variance (reportContrast S Q a n) (runLaw M.toSamplerData n))
      atTop (𝓝 (posteriorContrastVariance a (reportCov S Q))) := by
  unfold posteriorContrastVariance
  have h := tendsto_finsetSum Finset.univ (fun i _ => tendsto_finsetSum Finset.univ
    (fun j _ => ((statistic_covariance S hrev (Q i) (Q j)).const_mul (a j)).const_mul (a i)))
  apply h.congr
  intro n
  have hm (i) : MemLp (fun ω => a i * statistic S (Q i) n ω) 2 (runLaw M.toSamplerData n) :=
    (statistic_memLp_two S hrev (Q i) n).const_mul _
  unfold reportContrast
  rw [variance_fun_sum hm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [covariance_const_mul_left,covariance_const_mul_right]
  ring

/-- Ratio consistency on the original scale. A strictly positive limit
ensures the actual variance is positive on all sufficiently large rows. -/
theorem reportContrast_ratio (hrev : S.Reversible) (Q : Fin p → Report d H)
    {C : (n : ℕ) → Noise M.toSamplerData n → Matrix (Fin p) (Fin p) ℝ}
    (hc : ∀ i j, PosteriorConsistent M (fun n ω => C n ω i j) (reportCov S Q i j))
    (a : Fin p → ℝ) (ha : 0 < posteriorContrastVariance a (reportCov S Q)) :
    PosteriorConsistent M (fun n ω => (posteriorContrastVariance a (C n ω) / population n) /
      variance (reportContrast S Q a n) (runLaw M.toSamplerData n)) 1 := by
  let v := posteriorContrastVariance a (reportCov S Q)
  let V n := population n * variance (reportContrast S Q a n) (runLaw M.toSamplerData n)
  have hV : PosteriorConsistent M (fun n _ => V n) v := by
    refine ⟨fun _ => measurable_const,fun ε hε => ?_⟩
    have hl : Tendsto (fun n => |V n - v|) atTop (𝓝 0) := by
      simpa only [v,sub_self,abs_zero] using (reportContrast_variance S hrev Q a).sub_const v |>.abs
    apply tendsto_const_nhds.congr'
    filter_upwards [hl.eventually_lt_const hε] with n hn
    simp [hn.not_ge]
  have h := (posteriorContrastVariance_consistent a hc).mul (hV.inv ha.ne')
  change PosteriorConsistent M _ (v * v⁻¹) at h
  rw [mul_inv_cancel₀ ha.ne'] at h
  simpa only [div_eq_mul_inv,mul_inv,V,mul_assoc] using h

end ParticleReview
