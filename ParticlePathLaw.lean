module

public import ParticlePathSup
public import ParticleJointLaw
public import RecordCutPathMoments
import all ParticleAdaptiveCutMoments
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # A common scheduled path law from the joint report theorem

The covariance kernel is specified at each pair of times. The report
chosen for a coordinate may depend on its time. This includes strict
moving cuts as well as the signed tests of A1 and the responses of T1.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
namespace ParticleReview
variable {d a p : ℕ} {M : Model d} {B H : ℝ}
    {W : ∀ n, Noise M.toSamplerData n → ℝ → Fin a → ℝ}
    {K : ℝ → Fin a → ℝ → Fin a → ℝ}

def pathCovariance (K : ℝ → Fin a → ℝ → Fin a → ℝ)
    (t : Fin p → ClockInterval B) (i : Fin p → Fin a) : Matrix (Fin p) (Fin p) ℝ :=
  fun u v => K (t u) (i u) (t v) (i v)

/-- The same continuous centred Gaussian process describes all five fields. -/
structure ScheduledPathCLT (M : Model d) (B : ℝ)
    (W : ∀ n, Noise M.toSamplerData n → ℝ → Fin a → ℝ)
    (K : ℝ → Fin a → ℝ → Fin a → ℝ)
    (Q : ProbabilityMeasure (LimitPaths B (Fin a))) : Prop where
  evaluations : ∀ (p : ℕ) (t : Fin p → ClockInterval B) (i : Fin p → Fin a),
    (pathCovariance K t i).PosSemidef ∧
      (Q.map (pathEvaluation t i)).toMeasure = multivariateGaussian 0 (pathCovariance K t i)
  raw : J1Weak B (runLaw M.toSamplerData) Q.toMeasure W pathValue
  uniform : UniformWeak B (runLaw M.toSamplerData) Q.toMeasure
    (fun n ω => polygon B (n+2) (W n ω)) pathValue
  rawMoments : ProjectedPathMoments B (runLaw M.toSamplerData) W Q K
  polygonMoments : ProjectedPathMoments B (runLaw M.toSamplerData)
    (fun n ω => polygon B (n+2) (W n ω)) Q K

private theorem gaussian_path_moments (Q : ProbabilityMeasure (LimitPaths B (Fin a)))
    (hL : ∀ (p : ℕ) (t : Fin p → ClockInterval B) (i : Fin p → Fin a),
      (pathCovariance K t i).PosSemidef ∧
        (Q.map (pathEvaluation t i)).toMeasure = multivariateGaussian 0 (pathCovariance K t i)) :
    (∀ (t : ClockInterval B) i, (∫ w, pathValue w t i ∂Q.toMeasure) = 0) ∧
    (∀ (s t : ClockInterval B) i j, covEntry Q.toMeasure pathValue s i t j = K s i t j) := by
  constructor
  · intro t i
    let T := fun _ : Fin 1 => t
    let J := fun _ : Fin 1 => i
    let μ := multivariateGaussian 0 (pathCovariance K T J)
    let L := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    have h : Q.toMeasure.map (pathEvaluation T J) = μ := (hL 1 T J).2
    have hz : (∫ x, L x ∂μ) = 0 := by
      rw [L.integral_comp_id_comm IsGaussian.integrable_id]
      simp only [μ,integral_id_multivariateGaussian,map_zero]
    rw [← h,integral_map (continuous_pathEvaluation T J).measurable.aemeasurable
      L.continuous.measurable.aestronglyMeasurable] at hz
    simp only [pathValue,dite_eq_left t.2]
    exact hz
  · intro s t u v
    let T : Fin 2 → ClockInterval B := ![s,t]
    let J : Fin 2 → Fin a := ![u,v]
    let E := EuclideanSpace ℝ (Fin 2)
    let μ := multivariateGaussian 0 (pathCovariance K T J)
    have h : Q.toMeasure.map (pathEvaluation T J) = μ := (hL 2 T J).2
    have hp (k : Fin 2) : MemLp (fun x : E => x k) 2 μ :=
      IsGaussian.memLp_dual μ (EuclideanSpace.proj k) 2 (by norm_num)
    have hcov := (covariance_eq_sub (hp 0) (hp 1)).symm.trans
      (covariance_eval_multivariateGaussian (hL 2 T J).1 0 1)
    have hm (k : Fin 2) : Measurable (fun x : E => x k) := (EuclideanSpace.proj k).continuous.measurable
    have he := (continuous_pathEvaluation T J).measurable.aemeasurable (μ := Q.toMeasure)
    rw [← h,integral_map he ((hm 0).mul (hm 1)).aestronglyMeasurable,
      integral_map he (hm 0).aestronglyMeasurable, integral_map he (hm 1).aestronglyMeasurable] at hcov
    simp only [covEntry,pathValue,dite_eq_left s.2,dite_eq_left t.2]
    exact hcov

/-- G5.32 and G5.65–69. The finite-dimensional input is the physical
joint law at arbitrary deterministic evaluation times, with repetitions. -/
theorem PathInput.of_reports (h : PathInput M B W) (hmom : CoordinateBounds M B W)
    (S : RefreshSchedule M) (hrev : S.Reversible) (hH : 0 ≤ H)
    (R : ClockInterval B → Fin a → Report d H)
    (hW : ∀ (t : ClockInterval B) i n ω, W n ω t i = reportValue S (R t i) n ω)
    (hK : ∀ (p : ℕ) (t : Fin p → ClockInterval B) (i : Fin p → Fin a),
      pathCovariance K t i = reportCov S (fun j => R (t j) (i j))) :
    ∃ Q : ProbabilityMeasure (LimitPaths B (Fin a)), ScheduledPathCLT M B W K Q := by
  have hF (p : ℕ) (t : Fin p → ClockInterval B) (i : Fin p → Fin a) :
      (pathCovariance K t i).PosSemidef ∧
        TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun j => W n ω (t j) (i j)))
          atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (pathCovariance K t i)) := by
    rw [hK]
    simp_rw [hW]
    obtain ⟨hp,hd,_⟩ := jointCLT S hrev hH (fun j => R (t j) (i j))
    exact ⟨hp,hd⟩
  obtain ⟨Q,hQ,hL,hraw,hpoly⟩ := h.clt (fun _ => pathCovariance K) (fun p t i => (hF p t i).2)
  have hev := fun p t i => And.intro (hF p t i).1 (hL p t i)
  obtain ⟨hz,hk⟩ := gaussian_path_moments Q hev
  have hr := h.sup_integral hmom
  have hm := h.measurable_polygon
  obtain ⟨hmE,hiE,htE⟩ := h.error
  refine ⟨Q,hev,hraw,hpoly,?_,?_⟩
  · exact projectedMoments_of_approximation h.hB _ Q K hz hk W
      (fun n => (h.jumps n).measurable_value)
      (fun n => (h.jumps n).bounded) h.measurable_sup
      (fun j => ⟨_,fun n => ((hr j).choose_spec n).1⟩) _ hQ hm _ hmE hiE htE h.error_le
  · exact projectedMoments_of_approximation h.hB _ Q K hz hk
      (fun n ω => polygon B (n+2) (W n ω))
      (fun n t => ContinuousMap.measurable_iff_eval.mp (hm n) t)
      (fun n ω => ⟨_,forall_mem_range.mpr (pathPolygon W B n ω).norm_coe_le_norm⟩)
      h.measurable_polygon_sup (fun j => ⟨_,fun n => ((hr j).choose_spec n).2⟩)
      _ hQ hm (fun _ _ => 0) (fun _ => measurable_const) (fun _ => memLp_const (0:ℝ))
      (by simp) (fun n ω t => by
        change ‖pathPolygon W B n ω t - pathPolygon W B n ω t‖ ≤ 0
        simp)

end ParticleReview
