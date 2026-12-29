module

public import ParticleRawJointDefs
public import FullObservationGaussian
import LiveIncomingCutoff
import Mathlib.Probability.Moments.Covariance

/-! # Project the raw oracle covariance through the full continuous path map

G5.58–60 use a single source on the enlarged record, moving-cut and live
list. Projecting its covariance vector computes the ordered integrals in
both arguments, including the double integral for two evidence observations.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
open scoped Topology
namespace ParticleReview

variable {d m l : ℕ} {H : ℝ}

private theorem projectField_source_live (M : Model d) (F : Tests M m l)
    (X : ℝ → (Point d → ℝ) → ℝ) (s : ClockInterval H) (j : Fin l) :
    projectField M (evidenceTests M F) X s (fullSourceCoord m l (fullSourceLive j)) =
      projectField M (evidenceTests M F) X s (fullSourceCoord m l (fullSourceCut j)) -
        liveTraceCoeff M (F.base j) s *
          projectField M (evidenceTests M F) X s (fullSourceCoord m l (fullSourceCut F.oneIndex)) := by
  rcases s.2.1.eq_or_lt with h | h
  · simp [projectField,evidenceTests,liveProjection,liveTraceCoeff,← h,cutTest_r_zero]
  · simp [projectField,evidenceTests,liveProjection,liveTraceCoeff,h.ne',h,F.one_eq]

section Projection
variable (M : Model d) (κ : ℝ) (F : Tests M m l) (hH : 0 ≤ H)
    (Q : ProbabilityMeasure (LimitPaths H (FullSourceSlot m l)))
    (hQ : ∀ s t : ClockInterval H, ∀ u v, covEntry Q.toMeasure pathValue s u t v =
      rawJointCov M κ (evidenceTests M F) s (fullSourceCoord m l u) t (fullSourceCoord m l v))
    (h₂ : MemLp id 2 Q.toMeasure)
include hQ h₂

/-- Pairing the source with a projected scalar gives a continuous path
realizing the first-slot field of the raw covariance. -/
theorem raw_covarianceVector_fullObservationProjection (t : ClockInterval H) (j : Coord m l) :
    let Y := (pathCoordinateCLM t j).comp (fullObservationProjection M F hH)
    let K := fun u f => projectField M F (rawXiCov M κ u f) t j
    ∀ (u : ClockInterval H) a, covarianceVector Q.toMeasure Y u a =
      projectField M (evidenceTests M F) K u (fullSourceCoord m l a) := by
  let P := fullObservationProjection M F hH
  let G := evidenceTests M F
  let S := FullSourceSlot m l
  let μ := Q.toMeasure
  let Y : LimitPaths H S →L[ℝ] ℝ := (pathCoordinateCLM t j).comp P
  let U (u : ClockInterval H) (k : S) := covarianceVector μ (pathCoordinateCLM u k)
  let K (u : ℝ) (f : Point d → ℝ) := projectField M F (rawXiCov M κ u f) t j
  have hU (u v : ClockInterval H) (a b : S) :
      U u a v b = rawJointCov M κ G u (fullSourceCoord m l a) v (fullSourceCoord m l b) :=
    (covarianceVector_apply h₂ (pathCoordinateCLM v b) (pathCoordinateCLM u a)).trans
      ((covariance_pathCoordinate_eq h₂ u v a b).trans (hQ u v a b))
  have hbase (u : ClockInterval H) (a : Fin ((m+1)+l)) :
      Y (U u (.inl a)) = projectField M G K u (fullSourceCoord m l (.inl a)) := by
    let f := recordCutTest M G u (fullSourceList m l a)
    have hf (Z : ℝ → (Point d → ℝ) → ℝ) :
        projectField M G Z u (fullSourceCoord m l (.inl a)) = Z u f := by
      change projectField M G Z u (recordCutCoord (fullSourceList m l a)) =
        Z u (recordCutTest M G u (fullSourceList m l a))
      cases fullSourceList m l a <;> rfl
    rw [hf]
    apply fullObservationProjection_projectField M F hH (U u (.inl a)) (rawXiCov M κ u f)
    intro v b
    exact (hU u v (.inl a) b).trans (hf _)
  have hslots (u : ClockInterval H) (a : S) :
      Y (U u a) = projectField M G K u (fullSourceCoord m l a) := by
    cases a with
    | inl a => exact hbase u a
    | inr a =>
      let c := liveTraceCoeff M (F.base a) u
      have hc (b : Fin l) : Y (U u (fullSourceCut b)) =
          projectField M G K u (fullSourceCoord m l (fullSourceCut b)) :=
        hbase u (Fin.natAdd (m+1) b)
      have he : U u (fullSourceLive a) =
          U u (fullSourceCut a) - c • U u (fullSourceCut F.oneIndex) := by
        ext v b
        change U u (fullSourceLive a) v b =
          U u (fullSourceCut a) v b - c * U u (fullSourceCut F.oneIndex) v b
        simp only [hU,rawJointCov]
        exact projectField_source_live M F _ u a
      change Y (U u (fullSourceLive a)) = _
      rw [he,map_sub,map_smul,smul_eq_mul,hc,hc]
      exact (projectField_source_live M F K u a).symm
  intro _ _ u a
  exact (covarianceVector_apply h₂ (pathCoordinateCLM u a) Y).trans
    ((covariance_comm _ _).trans ((covarianceVector_apply h₂ Y (pathCoordinateCLM u a)).symm.trans
      (hslots u a)))

/-- The covariance of the mapped probability measure is the two-slot raw
projection for every pair of times and coordinates. -/
theorem raw_covEntry_fullObservationProjection (s t : ClockInterval H) (i j : Coord m l) :
    covEntry (Q.map (fullObservationProjection M F hH)).toMeasure pathValue s i t j =
      rawJointCov M κ F s i t j := by
  let P := fullObservationProjection M F hH
  let S := FullSourceSlot m l
  let μ := Q.toMeasure
  let Y : LimitPaths H S →L[ℝ] ℝ := (pathCoordinateCLM t j).comp P
  let K (u : ℝ) (f : Point d → ℝ) := projectField M F (rawXiCov M κ u f) t j
  let W := covarianceVector μ Y
  have hW := raw_covarianceVector_fullObservationProjection M κ F hH Q hQ h₂ t j
  have hP : P W s i = rawJointCov M κ F s i t j :=
    fullObservationProjection_projectField M F hH W K hW s i
  let X : LimitPaths H S →L[ℝ] ℝ := (pathCoordinateCLM s i).comp P
  have hc : covariance X Y μ = rawJointCov M κ F s i t j :=
    (covariance_comm _ _).trans ((covarianceVector_apply h₂ X Y).symm.trans hP)
  have hx : MemLp (fun w => X w) 2 μ := h₂.continuousLinearMap_comp X
  have hy : MemLp (fun w => Y w) 2 μ := h₂.continuousLinearMap_comp Y
  rw [covariance_eq_sub hx hy] at hc
  have hme (v : ClockInterval H) (k : Coord m l) :
      Measurable (fun w : LimitPaths H (Coord m l) => w v k) :=
    (measurable_pi_apply k).comp (ContinuousMap.measurable_eval v)
  simp only [covEntry,pathValue,dite_eq_left s.2,dite_eq_left t.2,ProbabilityMeasure.toMeasure_map]
  rw [integral_map (f := fun w : LimitPaths H (Coord m l) => w s i * w t j)
      P.continuous.aemeasurable ((hme s i).mul (hme t j)).aestronglyMeasurable,
    integral_map P.continuous.aemeasurable (hme s i).aestronglyMeasurable,
    integral_map P.continuous.aemeasurable (hme t j).aestronglyMeasurable]
  exact hc

end Projection

/-- The projected covariance fixes every contrast variance, so centered
Gaussian evaluation laws on the source need no separate variance formula. -/
theorem rawGaussianLaw_fullObservationProjection_of_centered (M : Model d) (κ : ℝ) (F : Tests M m l)
    (hH : 0 ≤ H) (Q : ProbabilityMeasure (LimitPaths H (FullSourceSlot m l)))
    (hQ : ∀ s t : ClockInterval H, ∀ u v, covEntry Q.toMeasure pathValue s u t v =
      rawJointCov M κ (evidenceTests M F) s (fullSourceCoord m l u) t (fullSourceCoord m l v))
    (hGauss : ∀ (k : ℕ) (t : Fin k → ClockInterval H) (j : Fin k → FullSourceSlot m l)
      (b : Fin k → ℝ),
      ∃ v : NNReal, Q.toMeasure.map (fun w => ∑ i, b i * w (t i) (j i)) = gaussianReal 0 v)
    (h₂ : MemLp id 2 Q.toMeasure) :
    RawGaussianLaw M κ F H (Q.map (fullObservationProjection M F hH)) := by
  let P := fullObservationProjection M F hH
  let ν := Q.map P
  have hc := raw_covEntry_fullObservationProjection M κ F hH Q hQ h₂
  refine ⟨hc,?_⟩
  intro k t c b q
  let E (i : Fin k) := pathCoordinateCLM (t i) (c i)
  let L := ∑ i, b i • E i
  have he (w : LimitPaths H (Coord m l)) : L w = ∑ i, b i * w (t i) (c i) := by
    simp [L,E,pathCoordinateCLM]
  have hν : MemLp id 2 ν.toMeasure := by
    rw [show ν.toMeasure = Q.toMeasure.map P from rfl]
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable P.continuous.aemeasurable).mpr
      (h₂.continuousLinearMap_comp P)
  have hE (i : Fin k) : MemLp (fun w => E i w) 2 ν.toMeasure := hν.continuousLinearMap_comp (E i)
  have hcov (i j : Fin k) : covariance (E i) (E j) ν.toMeasure =
      rawJointCov M κ F (t i) (c i) (t j) (c j) :=
    (covariance_pathCoordinate_eq hν (t i) (t j) (c i) (c j)).trans (hc _ _ _ _)
  have hv : variance L ν.toMeasure = q := by
    rw [funext he]
    change variance (fun w => ∑ i, b i * E i w) ν.toMeasure = q
    rw [variance_fun_sum (fun i => (hE i).const_mul (b i))]
    simp only [covariance_const_mul_left,covariance_const_mul_right,hcov,mul_assoc,mul_left_comm,q]
  have hg := gaussian_path_linear_of_evaluations Q h₂ hGauss (L.comp P)
  have hmap : ν.toMeasure.map L = Q.toMeasure.map (L.comp P) :=
    Measure.map_map L.continuous.measurable P.continuous.measurable
  have hvar : variance (L.comp P) Q.toMeasure = variance L ν.toMeasure := by
    rw [← variance_id_map (L.comp P).continuous.aemeasurable,
      ← variance_id_map L.continuous.aemeasurable,hmap]
  rw [hvar,hv,← hmap,funext he] at hg
  exact ⟨hv ▸ variance_nonneg L ν.toMeasure,hg⟩

/-- The full continuous observation law satisfies both challenge Gaussian clauses,
with the precise covariance quadratic form also for degenerate projections. -/
theorem rawGaussianLaw_fullObservationProjection (M : Model d) (κ : ℝ) (F : Tests M m l)
    (hH : 0 ≤ H) (Q : ProbabilityMeasure (LimitPaths H (FullSourceSlot m l)))
    (hQ : ∀ s t : ClockInterval H, ∀ u v, covEntry Q.toMeasure pathValue s u t v =
      rawJointCov M κ (evidenceTests M F) s (fullSourceCoord m l u) t (fullSourceCoord m l v))
    (hGauss : ∀ (k : ℕ) (t : Fin k → ClockInterval H) (j : Fin k → FullSourceSlot m l)
      (b : Fin k → ℝ),
      let q := ∑ u, ∑ v, b u * b v * rawJointCov M κ (evidenceTests M F)
        (t u) (fullSourceCoord m l (j u)) (t v) (fullSourceCoord m l (j v))
      0 ≤ q ∧ Q.toMeasure.map (fun w => ∑ i, b i * w (t i) (j i)) = gaussianReal 0 q.toNNReal)
    (h₂ : MemLp id 2 Q.toMeasure) :
    RawGaussianLaw M κ F H (Q.map (fullObservationProjection M F hH)) := by
  exact rawGaussianLaw_fullObservationProjection_of_centered M κ F hH Q hQ
    (fun k t j b => ⟨_, (hGauss k t j b).2⟩) h₂

end ParticleReview
