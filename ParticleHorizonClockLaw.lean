module

public import ParticleHorizonClockLocal
public import ParticlePlateauPositive
public import EvidenceInference
import InitialObservationCLT
import all InitialPathCLT

/-! # Gaussian inference for the current log clock at varying finite levels

The positive variance comes from the initialization even for reducible
schedules. The same family counts and elapsed-time correction used in G1
give a standard normal pivot on the physical row. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {t : ℝ} {u : ℕ → ℝ}

private theorem clock_record_clt (hrev : S.Reversible) (ht : 0 ≤ t) :
    TendstoInDistribution (reportValue S (clockRecord M ht)) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 (cutVariance S t).toNNReal) := by
  let Q := fun _ : Fin 1 => clockRecord M ht
  obtain ⟨hp,hd,_⟩ := report_joint_clt S hrev ht Q
  have he : 0 ≤ reportCov S Q 0 0 ∧ (multivariateGaussian 0 (reportCov S Q)).map
      (fun z => z 0) = gaussianReal 0 (reportCov S Q 0 0).toNNReal := by
    simpa only [Fin.sum_univ_one,one_mul] using
      gaussian_initial_linear_form hp (fun _ : Fin 1 => 0) (fun _ => 1)
  have hv := hd.continuous_comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  refine ⟨hv.forall_aemeasurable,aemeasurable_id,?_⟩
  convert! hv.tendsto using 2
  have hmap : (multivariateGaussian 0 (reportCov S Q)).map
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ∘ id) =
      gaussianReal 0 (cutVariance S t).toNNReal := he.2
  simp only [Measure.map_id,hmap]

/-- The scalar Gaussian limit, first moment and true variance for
deterministic observation times converging to a finite level. -/
theorem clock_local_clt (hrev : S.Reversible) (hu : ∀ n, 0 ≤ u n) (ht : 0 ≤ t)
    (hl : Tendsto u atTop (𝓝 t)) :
    let X := fun n ω => physicalClockError S n ω (u n)
    TendstoInDistribution X atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 (cutVariance S t).toNNReal) ∧
    Tendsto (fun n => ∫ ω, X n ω ∂runLaw M.toSamplerData n) atTop (𝓝 0) ∧
    Tendsto (fun n => population n * variance (fun ω => physicalClock S n ω (u n))
       (runLaw M.toSamplerData n)) atTop (𝓝 (cutVariance S t)) := by
  intro X
  let q := clockRecord M ht
  have hg := clock_local_gap S hrev hu ht hl
  refine ⟨tendstoInDistribution_of_row_perturbation (clock_record_clt S hrev ht)
    (fun n => measurable_physicalClockError S n (u n))
    (measurable_reportValue S q) (fun ε hε => hg.prob ε hε),?_⟩
  obtain ⟨hr,hd⟩ := report_approximation S hrev q
  let Y := S.generalDrivingNoise q.time (reportCurve S q 0) (reportCurve S q)
  have ha : RowL2 M (fun n ω => X n ω - Y n ω) :=
    (hg.add hd).congr fun _ _ => sub_add_sub_cancel ..
  have hy := driving_memLp S q.time.2 hr
  have hm := ha.mean hy (driving_mean S q.time.2 hr)
  have hv := driving_lpNorm_tendsto S hrev q.time hr
  have hs := ha.mixed ha hy hy hv hv (driving_second_moment S hrev q.time q.time hr hr)
  have hc := hs.sub (hm.mul hm)
  rw [mul_zero,sub_zero] at hc
  refine ⟨hm,hc.congr fun n => ?_⟩
  have hX : MemLp (X n) 2 (runLaw M.toSamplerData n) := by
    simpa only [Pi.add_def,sub_add_cancel,Y] using (ha.1 n).add (hy n)
  refine (covariance_eq_sub hX hX).symm.trans ?_
  have hN : 0 ≤ population n := by unfold population; positivity
  rw [covariance_self hX.aemeasurable]
  unfold X physicalClockError
  rw [variance_const_mul,variance_sub_const (measurable_physicalClock S n (u n)).aestronglyMeasurable,
    Real.sq_sqrt hN]

/-- Both clock normalizations on a single sequence of row laws.
The variance in the ratio is that of the actual observed log clock.
The fitted denominator gives zero upon nonpositive fitted variance. -/
structure ClockLimits (u : ℕ → ℝ) : Prop where
  bias : Tendsto (fun n => ∫ ω, physicalClockError S n ω (u n) ∂runLaw M.toSamplerData n)
    atTop (𝓝 0)
  variance : Tendsto (fun n => population n * ProbabilityTheory.variance
    (fun ω => physicalClock S n ω (u n)) (runLaw M.toSamplerData n) - cutVariance S (u n))
    atTop (𝓝 0)
  scale : Tendsto (fun n => population n * ProbabilityTheory.variance
    (fun ω => physicalClock S n ω (u n)) (runLaw M.toSamplerData n) / cutVariance S (u n))
    atTop (𝓝 1)
  ratio : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n {ω |
    ε ≤ |(clockFit S n ω (u n) / population n) / ProbabilityTheory.variance
      (fun ζ => physicalClock S n ζ (u n)) (runLaw M.toSamplerData n) - 1|}) atTop (𝓝 0)
  clt : TendstoInDistribution (fun n ω =>
    physicalClockError S n ω (u n) / Real.sqrt (cutVariance S (u n)))
    atTop id (runLaw M.toSamplerData) (gaussianReal 0 1)
  pivot : TendstoInDistribution (fun n ω =>
    physicalClockError S n ω (u n) / Real.sqrt (clockFit S n ω (u n)))
    atTop id (runLaw M.toSamplerData) (gaussianReal 0 1)

/-- Local inference requires a strictly positive limiting time. -/
theorem clock_local_inference (hrev : S.Reversible) (hu : ∀ n, 0 ≤ u n) (ht : 0 < t)
    (hl : Tendsto u atTop (𝓝 t)) : ClockLimits S u := by
  obtain ⟨hclt,hb,hvar⟩ := clock_local_clt S hrev hu ht.le hl
  obtain ⟨htrend,hfit⟩ := clock_local_fit S hrev hu ht.le hl
  have hv : 0 < cutVariance S t := clock_variance_pos S hrev ht
  refine ⟨hb,by simpa only [sub_self] using hvar.sub htrend,
    by simpa only [div_self hv.ne'] using! hvar.div htrend hv.ne',?_,?_,?_⟩
  · intro ε hε
    simpa only [div_div] using varianceRatio_of_common_limit (runLaw M.toSamplerData)
      (fun n ω => clockFit S n ω (u n)) _ hv hvar hfit.prob ε hε
  · refine studentized_gaussian_rows hv hclt (fun _ => measurable_const) ?_
    intro ε hε
    apply tendsto_const_nhds.congr'
    filter_upwards [Metric.tendsto_nhds.mp htrend ε hε] with n hn
    rw [Real.dist_eq] at hn
    simp [hn.not_ge]
  · exact studentized_gaussian_rows hv hclt (fun n => measurable_clockFit S n (u n)) hfit.prob

end ParticleReview.Shrinking
