module

public import MarkedPathCovariance
public import PosteriorCLT

/-! # Evidence in the joint posterior law

The marked likelihood projection and the original evidence coordinate coincide
almost surely. The time and evidence marginal of the reported posterior law
therefore has the same off-diagonal covariance as the bivariate stopping CLT. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction
namespace NestedSampling
variable {d m l p : ℕ} {H : ℝ}

/-- Covariance between a signed completed total and any original observation,
including a live likelihood at a different time. -/
theorem covariance_markedProjection_coordinate (M : Model d) (F : Tests M m l)
    (hH : 0 ≤ H) {ν : ProbabilityMeasure (LimitPaths H (Coord m l))}
    (hg : GaussianPathLaw M F H ν) (h₂ : MemLp id 2 ν.toMeasure)
    (s t : ClockInterval H) (i : Fin m) (j : Fin l) (h : F.record i = F.base j)
    (c : Coord m l) :
    covariance (fun w => markedProjectionPath hH i j w s) (fun w => w t c) ν.toMeasure =
      markedProjection M (F.record i) (fun u g => projectField M F (xiCov M u g) t c) s := by
  let μ := ν.toMeasure
  let Y := pathCoordinateCLM t c
  let V := covarianceVector μ Y
  have hv (v : ClockInterval H) (b : Coord m l) : V v b = limitCov M F v b t c :=
    (covarianceVector_apply h₂ (pathCoordinateCLM v b) Y).trans
      ((covariance_comm _ _).trans ((covariance_pathCoordinate_eq h₂ v t b c).trans (hg.1 v t b c)))
  let X := (ContinuousMap.evalCLM ℝ s).comp (markedProjectionPath hH i j)
  change covariance X Y μ = _
  exact (covariance_comm _ _).trans ((covarianceVector_apply h₂ X Y).symm.trans
    (markedProjectionPath_apply M F hH i j h (fun a g => projectField M F (xiCov M a g) t c) V (fun v => hv v (.record i)) (fun v => hv v (.live j)) s))

theorem posteriorMarkLimit_evidence_ae (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (hH : 0 ≤ H) {ν : ProbabilityMeasure (PosteriorPath p H)}
    (hg : GaussianPathLaw M (posteriorTests M f) H ν)
    (hm : PathMoments M (posteriorTests M f) H (fluctuation M (posteriorTests M f)) ν)
    (u : ClockInterval H) :
    ∀ᵐ w ∂ν.toMeasure, posteriorMarkLimit hH u w 0 = w u .evidence := by
  let F := posteriorTests M f
  let A := (ContinuousLinearMap.proj (0 : Fin (p+1))).comp (posteriorMarkLimit (p := p) hH u)
  let B := pathCoordinateCLM (ι := Coord (p+1) (p+2)) u .evidence
  let v := limitCov M F u .evidence u .evidence
  have h₂ := posteriorPath_memLp hm
  have ha : MemLp (fun w => A w) 2 ν.toMeasure := h₂.continuousLinearMap_comp A
  have hb : MemLp (fun w => B w) 2 ν.toMeasure := h₂.continuousLinearMap_comp B
  have haa : covariance A A ν.toMeasure = v :=
    covariance_posteriorMarkLimit M f hH hg hm u u 0 0
  have hbb : covariance B B ν.toMeasure = v :=
    (covariance_pathCoordinate_eq h₂ u u .evidence .evidence).trans (hg.1 u u _ _)
  have hab : covariance A B ν.toMeasure = v :=
    covariance_markedProjection_coordinate M F hH hg h₂ u u 0 (0 : Fin (p+1)).succ rfl .evidence
  let D := A-B
  have hz : variance D ν.toMeasure = 0 := by
    change variance (fun w => A w - B w) _ = 0
    rw [variance_fun_sub ha hb, ← covariance_self ha.aemeasurable,
      ← covariance_self hb.aemeasurable, haa,hbb,hab]
    ring
  have hd := gaussian_path_linear_of_evaluations ν h₂
    (fun k t c a => ⟨_,(hg.2 k t c a).2⟩) D
  have hD : HasLaw D (Measure.dirac 0) ν.toMeasure :=
    ⟨D.continuous.aemeasurable, by simpa only [hz,Real.toNNReal_zero,gaussianReal_zero_var] using hd⟩
  exact hD.ae_eq_of_dirac.mono fun _ he => sub_eq_zero.mp he

/-- The first two coordinates of the reported posterior limit recover the
cross-covariance of the exact bivariate stopping law. -/
theorem covariance_reportedPosterior_time_evidence (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (δ : ℝ) (hH : 0 ≤ H) {ν : ProbabilityMeasure (PosteriorPath p H)}
    (hg : GaussianPathLaw M (posteriorTests M f) H ν)
    (hm : PathMoments M (posteriorTests M f) H (fluctuation M (posteriorTests M f)) ν)
    (u : ClockInterval H) :
    covariance (fun w => (reportedPosteriorLimit M f δ hH u w).1)
      (fun w => (reportedPosteriorLimit M f δ hH u w).2.1) ν.toMeasure =
        jointStoppedEvidenceCov M (posteriorTests M f) δ u 0 1 := by
  let F := posteriorTests M f
  let V := pathCoordinateCLM (ι := Coord (p+1) (p+2)) u (.live F.likelihoodIndex)
  let E := pathCoordinateCLM (ι := Coord (p+1) (p+2)) u .evidence
  let c := stoppingSlope M δ u
  have h₂ := posteriorPath_memLp hm
  have hv : MemLp (fun w => V w) 2 ν.toMeasure := h₂.continuousLinearMap_comp V
  have he : MemLp (fun w => E w) 2 ν.toMeasure := h₂.continuousLinearMap_comp E
  have hvE : covariance V E ν.toMeasure = limitCov M F u (.live F.likelihoodIndex) u .evidence :=
    (covariance_pathCoordinate_eq h₂ u u _ _).trans (hg.1 u u _ _)
  have heE : covariance E E ν.toMeasure = limitCov M F u .evidence u .evidence :=
    (covariance_pathCoordinate_eq h₂ u u _ _).trans (hg.1 u u _ _)
  rw [jointStoppedEvidenceCov_cross]
  have hreplace := posteriorMarkLimit_evidence_ae M f hH hg hm u
  change covariance (fun w => ((1+δ)*r u*V w - δ*E w)/c)
    (fun w => posteriorMarkLimit hH u w 0) ν.toMeasure = _
  have hcong (X : PosteriorPath p H → ℝ) :
      covariance X (fun w => posteriorMarkLimit hH u w 0) ν.toMeasure = covariance X E ν.toMeasure := by
    unfold covariance
    rw [integral_congr_ae (show (fun w => posteriorMarkLimit hH u w 0) =ᵐ[ν.toMeasure] E from hreplace)]
    exact integral_congr_ae (hreplace.mono fun w hw => by simp only [hw]; rfl)
  rw [hcong]
  simp only [div_eq_mul_inv]
  rw [covariance_mul_const_left,covariance_fun_sub_left (hv.const_mul _) (he.const_mul _) he,
    covariance_const_mul_left,covariance_const_mul_left,hvE,heE]

/-- Signed integrated covariance of the completed mark with an original coordinate. -/
def posteriorMarkRawCov (M : Model d) (f : Fin p → Point d →ᵇ ℝ) (t : ℝ)
    (i : Fin (p+1)) (c : Coord (p+1) (p+2)) : ℝ :=
  markedProjection M (posteriorMark M f i)
    (fun u g => projectField M (posteriorTests M f) (xiCov M u g) t c) t

/-- Every time–ratio entry of the stopped posterior Gaussian. Both likelihood and
marked covariances use the same finite-time live and evidence coordinates. -/
theorem covariance_reportedPosterior_time_ratio (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (δ : ℝ) (hH : 0 ≤ H) {ν : ProbabilityMeasure (PosteriorPath p H)}
    (hg : GaussianPathLaw M (posteriorTests M f) H ν)
    (hm : PathMoments M (posteriorTests M f) H (fluctuation M (posteriorTests M f)) ν)
    (u : ClockInterval H) (i : Fin p) :
    let j := Coord.live (posteriorTests M f).likelihoodIndex
    let D := fun c => posteriorMarkRawCov M f u i.succ c -
      posteriorExpectation M f i * posteriorMarkRawCov M f u 0 c
    covariance (fun w => (reportedPosteriorLimit M f δ hH u w).1)
      (fun w => (reportedPosteriorLimit M f δ hH u w).2.2 i) ν.toMeasure =
        ((1+δ)*r u*D j - δ*D .evidence) / stoppingSlope M δ u / M.evidence := by
  intro j D
  let F := posteriorTests M f
  let E (c : Coord (p+1) (p+2)) := pathCoordinateCLM u c
  let X (k : Fin (p+1)) := (ContinuousLinearMap.proj k).comp (posteriorMarkLimit (p := p) hH u)
  let θ := posteriorExpectation M f i
  have h₂ := posteriorPath_memLp hm
  have he (c) : MemLp (fun w => E c w) 2 ν.toMeasure := h₂.continuousLinearMap_comp _
  have hx (k) : MemLp (fun w => X k w) 2 ν.toMeasure := h₂.continuousLinearMap_comp _
  have hcov (k c) : covariance (E c) (X k) ν.toMeasure = posteriorMarkRawCov M f u k c :=
    (covariance_comm _ _).trans (covariance_markedProjection_coordinate M F hH hg h₂
      u u k k.succ rfl c)
  let R := fun w => X i.succ w - θ * X 0 w
  have hr : MemLp R 2 ν.toMeasure := (hx i.succ).sub ((hx 0).const_mul _)
  have hR (c) : covariance (E c) R ν.toMeasure = D c := by
    dsimp only [R]
    rw [covariance_fun_sub_right (he _) (hx _) ((hx 0).const_mul _),covariance_const_mul_right,
      hcov,hcov]
  change covariance (fun w => ((1+δ)*r u*E j w - δ*E .evidence w) / stoppingSlope M δ u)
    (fun w => M.evidence⁻¹ * R w) ν.toMeasure = _
  simp only [div_eq_mul_inv]
  rw [covariance_const_mul_right,covariance_mul_const_left,
    covariance_fun_sub_left ((he j).const_mul _) ((he .evidence).const_mul _) hr,
    covariance_const_mul_left,covariance_const_mul_left,hR,hR]
  ring

/-- Projecting any limit in `reportedPosterior_clt` to its first two entries
recovers the full bivariate Gaussian law. The two physical row projections
agree exactly, so uniqueness of the weak limit also covers singular laws. -/
theorem reportedPosterior_time_evidence_law (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {A : Ω → ℝ × ℝ × (Fin p → ℝ)}
    (hw : TendstoInDistribution (reportedPosteriorErrors M f δ t) Filter.atTop
      A (runLaw M.toSamplerData) ν) :
    ν.map (fun w => WithLp.toLp 2 ![(A w).1, (A w).2.1]) =
      multivariateGaussian 0 (jointStoppedEvidenceCov M (posteriorTests M f) δ t) := by
  let P := fun q : ℝ × ℝ × (Fin p → ℝ) => WithLp.toLp 2 ![q.1, q.2.1]
  have hp : Continuous P := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
  have hpair : TendstoInDistribution (fun n ω => WithLp.toLp 2 (jointStoppedEvidence M hδ t n ω))
      Filter.atTop (P ∘ A) (runLaw M.toSamplerData) ν := by
    apply (hw.continuous_comp hp).congr _ Filter.EventuallyEq.rfl
    intro n
    apply ae_of_all
    intro ω
    have hs : stoppedTotal M hδ n ω = total M.toSamplerData n ω (stopIndex M.toSamplerData n ω δ) :=
      Option.some.inj ((reportedEvidence_of_pos M hδ n ω).symm.trans
        (reportedEvidence_of_hit _ _ _ _ (stopExists_of_pos M n ω hδ)))
    simp only [Function.comp_apply, P, reportedPosteriorErrors, posteriorErrors, jointStoppedEvidence, hs]
  exact (tendstoInDistribution_unique _ hpair
    (jointStoppedEvidence_clt M (posteriorTests M f) hδ ht heq)).trans Measure.map_id

end NestedSampling
