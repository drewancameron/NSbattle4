module

public import GaussianEvidenceCovariance
public import MarkedResponse
public import PosteriorPaths

/-! # The covariance of two signed completed path projections (G5.58–61) -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction
namespace NestedSampling

variable {d m l p : ℕ} {H : ℝ}

theorem markedProjectionPath_apply (M : Model d) (F : Tests M m l)
    (hH : 0 ≤ H) (i : Fin m) (j : Fin l) (hj : F.record i = F.base j)
    (X : ℝ → (Point d → ℝ) → ℝ) (w : LimitPaths H (Coord m l))
    (hx : ∀ u : ClockInterval H, w u (.record i) = X u (F.record i))
    (hv : ∀ u : ClockInterval H, w u (.live j) = liveProjection M X u (F.base j))
    (t : ClockInterval H) :
    markedProjectionPath hH i j w t = markedProjection M (F.record i) X t := by
  exact evidenceProjectionPath_eq_Ioo hH
    (markedCoordPath (.record i) w, markedCoordPath (.live j) w)
    (fun s => X s (F.record i)) (fun s => liveProjection M X s (F.record i))
    (fun s => (hx s).symm) (fun s => by rw [hj]; exact (hv s).symm) t

/-- The inner path projection is taken before the outer one. The live
coordinate at the initial time uses the untrimmed empirical mean. -/
theorem covariance_markedProjectionPath (M : Model d) (F : Tests M m l)
    (hH : 0 ≤ H) {ν : ProbabilityMeasure (LimitPaths H (Coord m l))}
    (hg : GaussianPathLaw M F H ν) (h₂ : MemLp id 2 ν.toMeasure)
    (s t : ClockInterval H) (i k : Fin m) (j b : Fin l)
    (hj : F.record i = F.base j) (hb : F.record k = F.base b) :
    covariance (fun w => markedProjectionPath hH i j w s)
      (fun w => markedProjectionPath hH k b w t) ν.toMeasure =
      markedLimitCov M s (F.record i) t (F.record k) := by
  let μ := ν.toMeasure
  let X := (ContinuousMap.evalCLM ℝ s).comp (markedProjectionPath hH i j)
  let Y := (ContinuousMap.evalCLM ℝ t).comp (markedProjectionPath hH k b)
  let U (u : ClockInterval H) (a : Coord m l) := covarianceVector μ (pathCoordinateCLM u a)
  let K (u : ℝ) (f : Point d → ℝ) := markedProjection M (F.record k) (xiCov M u f) t
  have hU (u v : ClockInterval H) (a c : Coord m l) :
      U u a v c = limitCov M F u a v c :=
    (covarianceVector_apply h₂ (pathCoordinateCLM v c) (pathCoordinateCLM u a)).trans
      ((covariance_pathCoordinate_eq h₂ u v a c).trans (hg.1 u v a c))
  have hbase (u : ClockInterval H) (a : Coord m l) (f : Point d → ℝ)
      (ha : ∀ Z, projectField M F Z u a = Z u f) : Y (U u a) = K u f := by
    apply markedProjectionPath_apply M F hH k b hb (xiCov M u f) (U u a) _ _ t
    · intro v
      exact (hU u v a (.record k)).trans (ha _)
    · intro v
      exact (hU u v a (.live b)).trans (ha _)
  have hcut (u : ClockInterval H) (a : Fin l) :
      Y (U u (.cut a)) = K u (cutTest M (r u) (F.base a)) :=
    hbase u (.cut a) _ (fun _ => rfl)
  have hlive (u : ClockInterval H) : Y (U u (.live j)) = liveProjection M K u (F.base j) := by
    by_cases h : (u:ℝ) = 0
    · have he : U u (.live j) = U u (.record i) := by
        ext v c
        simp only [hU,limitCov,projectField,liveProjection,h,hj,ite_true]
      rw [he,hbase u (.record i) (F.record i) (fun _ => rfl)]
      simp [liveProjection,h,hj]
    · have he : U u (.live j) = U u (.cut j) - tau M (r u) (F.base j) • U u (.cut F.oneIndex) := by
        ext v c
        change U u (.live j) v c = U u (.cut j) v c - tau M (r u) (F.base j) * U u (.cut F.oneIndex) v c
        simp only [hU,limitCov,projectField,liveProjection,h,F.one_eq,ite_false]
      rw [he,map_sub,map_smul,smul_eq_mul,hcut,hcut,F.one_eq]
      simp [liveProjection,h]
  have hW (u : ClockInterval H) (a : Coord m l) :
      covarianceVector μ Y u a = Y (U u a) :=
    (covarianceVector_apply h₂ (pathCoordinateCLM u a) Y).trans
      ((covariance_comm _ _).trans (covarianceVector_apply h₂ Y (pathCoordinateCLM u a)).symm)
  change covariance X Y μ = _
  apply (covariance_comm _ _).trans
  apply (covarianceVector_apply h₂ X Y).symm.trans
  exact markedProjectionPath_apply M F hH i j hj K _ (fun u =>
    (hW u _).trans (hbase u (.record i) _ (fun _ => rfl))) (fun u => (hW u _).trans (hlive u)) s

theorem posteriorPath_memLp {M : Model d} {f : Fin p → Point d →ᵇ ℝ}
    {ν : ProbabilityMeasure (PosteriorPath p H)}
    (hm : PathMoments M (posteriorTests M f) H (fluctuation M (posteriorTests M f)) ν) :
    MemLp id 2 ν.toMeasure := by
  have he (w : PosteriorPath p H) : pathSup H (pathValue w) = ‖w‖ := by
    rw [ContinuousMap.norm_eq_iSup_norm,pathSup]
    exact iSup_congr fun t => by simp [pathValue,t.2]
  apply (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr
  simpa only [he,id_eq] using hm.finiteLimit 2

theorem covariance_posteriorMarkLimit (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (hH : 0 ≤ H) {ν : ProbabilityMeasure (PosteriorPath p H)}
    (hg : GaussianPathLaw M (posteriorTests M f) H ν)
    (hm : PathMoments M (posteriorTests M f) H (fluctuation M (posteriorTests M f)) ν)
    (s t : ClockInterval H) (i j : Fin (p+1)) :
    covariance (fun w => posteriorMarkLimit hH s w i) (fun w => posteriorMarkLimit hH t w j)
      ν.toMeasure = markedLimitCov M s (posteriorMark M f i) t (posteriorMark M f j) :=
  covariance_markedProjectionPath M (posteriorTests M f) hH hg (posteriorPath_memLp hm)
    s t i j i.succ j.succ rfl rfl

theorem posteriorMark_bb (M : Model d) (f : Fin p → Point d →ᵇ ℝ) (i : Fin (p+1)) :
    EvidenceBounds.BB (posteriorMark M f i) :=
  ⟨(continuous_posteriorMark M f i).measurable,bounded_posteriorMark M f i⟩

theorem covariance_posteriorMarkLimit_zero (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (hH : 0 ≤ H) {ν : ProbabilityMeasure (PosteriorPath p H)}
    (hg : GaussianPathLaw M (posteriorTests M f) H ν)
    (hm : PathMoments M (posteriorTests M f) H (fluctuation M (posteriorTests M f)) ν)
    (i j : Fin (p+1)) :
    let z : ClockInterval H := ⟨0,le_rfl,hH⟩
    covariance (fun w => posteriorMarkLimit hH z w i) (fun w => posteriorMarkLimit hH z w j)
      ν.toMeasure = testCov (fun h => ∫ x, h x ∂M.prior) (posteriorMark M f i) (posteriorMark M f j) := by
  intro z
  exact (covariance_posteriorMarkLimit M f hH hg hm z z i j).trans
    (markedLimitCov_zero M (posteriorMark_bb M f i) (posteriorMark_bb M f j))

/-- The signed Gram matrix before the ratio derivative. Index zero denotes evidence. -/
def posteriorMarkCov (M : Model d) (f : Fin p → Point d →ᵇ ℝ) (t : ℝ) :
    Matrix (Fin (p+1)) (Fin (p+1)) ℝ :=
  fun i j => markedLimitCov M t (posteriorMark M f i) t (posteriorMark M f j)

/-- Entrywise ratio transformation, with the inverse evidence squared. -/
def posteriorRatioCov (z : ℝ) (θ : Fin p → ℝ)
    (C : Matrix (Fin (p+1)) (Fin (p+1)) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j => z⁻¹ * (z⁻¹ * (C i.succ j.succ - θ j * C i.succ 0 - θ i * C 0 j.succ +
    θ i * (θ j * C 0 0)))

def posteriorCov (M : Model d) (f : Fin p → Point d →ᵇ ℝ) (t : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  posteriorRatioCov M.evidence (posteriorExpectation M f) (posteriorMarkCov M f t)

theorem covariance_posteriorLimit (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (hH : 0 ≤ H) {ν : ProbabilityMeasure (PosteriorPath p H)}
    (hg : GaussianPathLaw M (posteriorTests M f) H ν)
    (hm : PathMoments M (posteriorTests M f) H (fluctuation M (posteriorTests M f)) ν)
    (t : ClockInterval H) (i j : Fin p) :
    covariance (fun w => (posteriorLimit M f hH t w).2 i)
      (fun w => (posteriorLimit M f hH t w).2 j) ν.toMeasure = posteriorCov M f t i j := by
  let X (k : Fin (p+1)) (w : PosteriorPath p H) := posteriorMarkLimit hH t w k
  let θ := posteriorExpectation M f
  have hx (k) : MemLp (X k) 2 ν.toMeasure :=
    (posteriorPath_memLp hm).continuousLinearMap_comp
      ((ContinuousLinearMap.proj k).comp (posteriorMarkLimit hH t))
  have hc (a b) : covariance (X a) (X b) ν.toMeasure = posteriorMarkCov M f t a b :=
    covariance_posteriorMarkLimit M f hH hg hm t t a b
  change covariance (fun w => M.evidence⁻¹ * (X i.succ w - θ i * X 0 w))
      (fun w => M.evidence⁻¹ * (X j.succ w - θ j * X 0 w)) ν.toMeasure = _
  rw [covariance_const_mul_left,covariance_const_mul_right,
    covariance_fun_sub_fun_sub (hx _) ((hx 0).const_mul _) (hx _) ((hx 0).const_mul _),
    covariance_const_mul_right,covariance_const_mul_left,covariance_const_mul_left,
    covariance_const_mul_right,hc,hc,hc,hc]
  rfl

end NestedSampling
