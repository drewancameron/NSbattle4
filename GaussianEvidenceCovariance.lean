module

public import FullObservationProjection
import LiveIncomingCutoff
import Mathlib.Probability.Moments.Covariance

/-! # Covariances of the full path projection, including integrated evidence (G5.58–60) -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace NestedSampling

section Bochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

/-- The covariance with one scalar observation, retained as an element of the
original Banach space. For a path-valued law, this is a continuous path. -/
private def covarianceVector (μ : Measure E) (Y : E →L[ℝ] ℝ) : E :=
  (∫ w, Y w • w ∂μ) - (∫ w, Y w ∂μ) • (∫ w, w ∂μ)

/-- Evaluation, time integration, and any other continuous linear observation
may be taken inside the centered vector moment. Hölder gives Bochner
integrability on the original probability space. -/
private theorem covarianceVector_apply {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (X Y : E →L[ℝ] ℝ) :
    X (covarianceVector μ Y) = covariance Y X μ := by
  have hy : MemLp (fun w => Y w) 2 μ := hμ.continuousLinearMap_comp Y
  have hx : MemLp (fun w => X w) 2 μ := hμ.continuousLinearMap_comp X
  have hi : Integrable (fun w => Y w • w) μ := memLp_one_iff_integrable.mp (hy.smul hμ)
  have hw : Integrable (fun w : E => w) μ := hμ.integrable (by norm_num)
  rw [covarianceVector,map_sub,map_smul,← X.integral_comp_comm hi,
    ← X.integral_comp_comm hw,covariance_eq_sub hy hx]
  simp only [map_smul,smul_eq_mul,Pi.mul_apply]

end Bochner

/-- Continuous linear evaluation at a time and a coordinate. -/
def pathCoordinateCLM {H : ℝ} {ι : Type*} [Fintype ι] (t : ClockInterval H) (j : ι) :
    LimitPaths H ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (ContinuousMap.evalCLM ℝ t)

/-- Covariance of the evaluation maps is the challenge path covariance entry. -/
theorem covariance_pathCoordinate_eq {H : ℝ} {ι : Type*} [Fintype ι]
    {μ : Measure (LimitPaths H ι)} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (s t : ClockInterval H) (i j : ι) :
    covariance (pathCoordinateCLM s i) (pathCoordinateCLM t j) μ =
      covEntry μ pathValue s i t j := by
  have hs : MemLp (fun w => pathCoordinateCLM s i w) 2 μ := hμ.continuousLinearMap_comp _
  have ht : MemLp (fun w => pathCoordinateCLM t j w) 2 μ := hμ.continuousLinearMap_comp _
  rw [covariance_eq_sub hs ht]
  simp only [covEntry,pathValue,dite_eq_left s.2,dite_eq_left t.2,Pi.mul_apply]
  rfl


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

/-- G5.58–60. Project the path-valued covariance in each argument. A
continuous linear map commutes with the Bochner integral defining that
covariance, including when the map contains the likelihood time integral.
When both coordinates are evidence this applies the two actual integrals on
their respective time intervals in the order prescribed by `limitCov`. -/
theorem covEntry_fullObservationProjection (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (Q : ProbabilityMeasure (LimitPaths H (FullSourceSlot m l)))
    (hQ : ∀ s t : ClockInterval H, ∀ u v, covEntry Q.toMeasure pathValue s u t v =
      limitCov M (evidenceTests M F) s (fullSourceCoord m l u) t (fullSourceCoord m l v))
    (h₂ : MemLp id 2 Q.toMeasure) (s t : ClockInterval H) (i j : Coord m l) :
    covEntry (Q.map (fullObservationProjection M F hH)).toMeasure pathValue s i t j =
      limitCov M F s i t j := by
  let P := fullObservationProjection M F hH
  let G := evidenceTests M F
  let S := FullSourceSlot m l
  let μ := Q.toMeasure
  let Y : LimitPaths H S →L[ℝ] ℝ := (pathCoordinateCLM t j).comp P
  let U (u : ClockInterval H) (k : S) := covarianceVector μ (pathCoordinateCLM u k)
  let K (u : ℝ) (f : Point d → ℝ) := projectField M F (xiCov M u f) t j
  have hU (u v : ClockInterval H) (a b : S) :
      U u a v b = limitCov M G u (fullSourceCoord m l a) v (fullSourceCoord m l b) :=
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
    apply fullObservationProjection_projectField M F hH (U u (.inl a)) (xiCov M u f)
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
        simp only [hU,limitCov]
        exact projectField_source_live M F _ u a
      change Y (U u (fullSourceLive a)) = _
      rw [he,map_sub,map_smul,smul_eq_mul,hc,hc]
      exact (projectField_source_live M F K u a).symm
  let W := covarianceVector μ Y
  have hW (u : ClockInterval H) (a : S) :
      W u a = projectField M G K u (fullSourceCoord m l a) := by
    exact (covarianceVector_apply h₂ (pathCoordinateCLM u a) Y).trans
      ((covariance_comm _ _).trans ((covarianceVector_apply h₂ Y (pathCoordinateCLM u a)).symm.trans
        (hslots u a)))
  have hP : P W s i = limitCov M F s i t j :=
    fullObservationProjection_projectField M F hH W K hW s i
  let X : LimitPaths H S →L[ℝ] ℝ := (pathCoordinateCLM s i).comp P
  have hc : covariance X Y μ = limitCov M F s i t j :=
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

end NestedSampling
