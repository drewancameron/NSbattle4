module

public import ParticleAdaptiveMarkedError
public import ParticleRawSourceApproxCut
public import ParticleRawVariance
import FullObservationGaussian

/-! # Three source records for a bounded Borel total

The full mark, its strict moving cut and the unit cut determine the integral
projection. The Gaussian source and the covariance of every continuous
linear functional of it are the same for the two raw samplers. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace ParticleReview

variable {d : ℕ} {M : Model d} {H κ B : ℝ} {f : Point d → ℝ}

def borelTotalTests (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) : Fin 3 → RecordCutTest d :=
  ![⟨f,hf,⟨B,hb⟩,false⟩, ⟨f,hf,⟨B,hb⟩,true⟩, .unitCut d]

def borelTotalSource (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (i : Fin 3) : PhysicalTest d :=
  .recordCut (borelTotalTests hf hb i)

/-- A consequence of the physical path law for general continuous linear
observations, including the integrated live projection. -/
theorem rawPhysical_linear {a : ℕ} {G : Fin a → PhysicalTest d}
    {Q : ProbabilityMeasure (LimitPaths H (Fin a))} {A : AdaptiveRule M}
    (hQ : RawPhysicalEvaluations M κ G Q) (h : A.RawPhysicalPathCLT κ G Q)
    (D : LimitPaths H (Fin a) →L[ℝ] ℝ) :
    Q.toMeasure.map D = gaussianReal 0 (variance D Q.toMeasure).toNNReal := by
  refine gaussian_path_linear_of_evaluations Q ?_ (fun n t i b => ⟨_,(hQ.gaussian n t i b).2⟩) D
  have he (w : LimitPaths H (Fin a)) : pathSup H (pathValue w) = ‖w‖ := by
    rw [ContinuousMap.norm_eq_iSup_norm, pathSup]
    exact iSup_congr fun u => by simp [pathValue, u.2]
  apply (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr
  simpa only [he, id_eq] using h.rawMoments.finiteLimit 2

theorem rawPhysical_polygon {a : ℕ} {G : Fin a → PhysicalTest d}
    {Q : ProbabilityMeasure (LimitPaths H (Fin a))} {A : AdaptiveRule M}
    (h : A.RawPhysicalPathCLT κ G Q) :
    TendstoInDistribution (A.physicalPolygonPath G H)
      atTop id (runLaw M.toSamplerData) Q.toMeasure := by
  obtain ⟨W,V,hW,hV,_,_,hw⟩ := h.uniform
  apply hw.congr
  · intro n
    filter_upwards [hW n] with ω hω
    exact ContinuousMap.ext (hω ·)
  · filter_upwards [hV] with w hw
    ext s i
    simpa [pathValue,s.2] using congrFun (hw s) i

theorem borelTotalSource_approx (hκ : 0 < κ) (hH : 0 ≤ H)
    {A : AdaptiveRule M} (hA : A = rawRule M κ ∨ A = rawOracleRule M κ)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (hint : RowL2 M (fun n ω => ∫ s in Ioc 0 H, |A.liveResidual n f ω s|)) :
    ∃ E, RowL2 M E ∧ ∀ n ω (s : ClockInterval H),
      |A.markedFluctuation n ω s f - borelTotalMap M hH f hf hb
        (A.physicalPolygonPath (borelTotalSource hf hb) H n ω) s| ≤ E n ω := by
  let G := borelTotalTests hf hb
  let P := fun n ω => A.physicalPolygonPath (borelTotalSource hf hb) H n ω
  let R := fun n ω => pathSup H (A.recordCutValue G n ω - A.recordCutPolygon G H n ω)
  have hR : RowL2 M R := (raw_recordCut_polygon_error hκ hH hA G).2
  have hB : RowL2 M (fun n _ => 2 * B / Real.sqrt (population n)) := by
    refine ⟨fun _ => memLp_const _, ?_⟩
    have hN : Tendsto population atTop atTop := by
      unfold population
      exact tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
    have hlim := (Tendsto.const_div_atTop (Real.tendsto_sqrt_atTop.comp hN) (2*B)).abs
    rw [abs_zero] at hlim
    apply hlim.congr
    intro n
    simp [lpNorm_const', Measure.real, abs_div, abs_mul]
  refine ⟨_,(hB.add (hR.const_mul (1+H*(2+B)))).add hint, fun n ω s => ?_⟩
  have he (i : Fin 3) (u : ClockInterval H) :
      |A.recordCutValue G n ω u i - P n ω u i| ≤ R n ω :=
    (norm_le_pi_norm (A.recordCutValue G n ω u - A.recordCutPolygonPath G H n ω u) i).trans
      (A.recordCut_error_le G hH n ω u)
  exact A.borelTotalMap_error hH n ω hf hb (P n ω) (he 0) (he 1) (he 2) s

end ParticleReview
