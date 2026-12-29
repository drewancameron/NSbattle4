module

public import ParticleRawGaussianProjection
public import ParticleRawVariance
public import StoppingCrossing
public import ParticleRawBackwardPositive
import ShellConsequences
import SurfaceFiniteness

/-! # Regularity of the projected raw covariance

A four-coordinate physical law pairs an arbitrary bounded Borel mark with
the three inputs to the evidence integrand. For the outer integral the
continuous covariance vector of the projected source supplies both paths.
These are deterministic integrability statements for the kernel in G5.57–60.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
open scoped Topology
namespace ParticleReview

variable {d m l : ℕ} {H κ : ℝ} (M : Model d)

/-- On a fixed mass shell, likelihood is constant and the surface measure
weighted by the coarea density has mass one. -/
theorem rawGaussian_tau_likelihood {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    tau M a M.likelihood = M.likelihoodMass a := by
  calc
    _ = M.likelihoodMass a * tau M a (fun _ => 1) := by
      rw [tau, tau, ← integral_const_mul]
      apply setIntegral_congr_fun (measurableSet_eq_fun M.measurable_mass measurable_const)
      intro x hx
      change M.mass x = a at hx
      simp only [← hx, M.likelihoodMass_mass, one_mul]
    _ = _ := by rw [surface_unit_of_model M a ha, mul_one]

theorem raw_inner_evidence (hκ : 0 < κ) (hH : 0 ≤ H) (t : ℝ) (ht : t ∈ Icc 0 H)
    (v : ℝ) (hv : v ∈ Icc 0 H) (f : Point d → ℝ) (hf : Measurable f)
    (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    IntegrableOn (evidenceIntegrand M (rawXiCov M κ t f)) (Ioo 0 v) := by
  let T : ClockInterval H := ⟨t, ht⟩
  let L (b : Bool) : PhysicalTest d := .recordCut ⟨M.likelihood, M.toSamplerData.likelihood_measurable,
    ⟨1, fun x => (abs_of_pos (M.likelihood_pos x)).trans_le (M.likelihood_le_one x)⟩, b⟩
  let F : Fin 4 → PhysicalTest d :=
    ![.recordCut ⟨f, hf, bf, false⟩, L false, L true, .recordCut (.unitCut d)]
  obtain ⟨Q, hQ, hlim⟩ := commonRawGaussianPhysicalPathLaw_with_moments M hκ hH F
  have h₂ : MemLp id 2 Q.toMeasure := by
    have he (w : LimitPaths H (Fin 4)) : pathSup H (pathValue w) = ‖w‖ := by
      rw [ContinuousMap.norm_eq_iSup_norm, pathSup]
      exact iSup_congr fun u => by simp [pathValue, u.2]
    apply (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr
    simpa only [he, id_eq] using (hlim _ (.inl rfl)).rawMoments.finiteLimit 2
  let W := covarianceVector Q.toMeasure (pathCoordinateCLM T 0)
  have hw (s : ClockInterval H) (i : Fin 4) :
      W s i = rawPhysicalCov M κ T (F 0) s (F i) :=
    (covarianceVector_apply h₂ (pathCoordinateCLM s i) (pathCoordinateCLM T 0)).trans
      ((covariance_pathCoordinate_eq h₂ T s 0 i).trans (hQ.covariance T s 0 i))
  let X (i : Fin 4) (s : ℝ) := W (projIcc 0 H hH s) i
  have hx (i : Fin 4) : Continuous (X i) :=
    (continuous_apply i).comp (W.continuous.comp continuous_projIcc)
  have hr : Continuous r := Real.continuous_exp.comp continuous_neg
  let B (s : ℝ) := r s * (X 1 s - (X 2 s - M.likelihoodMass (r s) * X 3 s))
  have hb : Continuous B := hr.mul ((hx 1).sub
    ((hx 2).sub ((M.continuous_likelihoodMass.comp hr).mul (hx 3))))
  apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le hv.1).mp
    (hb.intervalIntegrable 0 v)).congr_fun _ measurableSet_Ioo
  intro s hs
  have hs' : s ∈ Icc 0 H := ⟨hs.1.le, hs.2.le.trans hv.2⟩
  have hmass : r s ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs.1)⟩
  simp only [B, X, projIcc_of_mem hH hs', hw, evidenceIntegrand, liveProjection, hs.1.ne',
    ite_false, rawGaussian_tau_likelihood M hmass, rawPhysicalCov]
  simp [T, F, L, PhysicalTest.weight, PhysicalTest.basis, RecordCutTest.test, RecordCutTest.unitCut]

section Source
variable (κ : ℝ) (F : Tests M m l) (hH : 0 ≤ H)
    (Q : ProbabilityMeasure (LimitPaths H (FullSourceSlot m l)))
    (hQ : ∀ s t : ClockInterval H, ∀ u v, covEntry Q.toMeasure pathValue s u t v =
      rawJointCov M κ (evidenceTests M F) s (fullSourceCoord m l u) t (fullSourceCoord m l v))
    (h₂ : MemLp id 2 Q.toMeasure)
include hQ h₂ hH

theorem raw_outer_evidence (t : ℝ) (ht : t ∈ Icc 0 H)
    (v : ℝ) (hv : v ∈ Icc 0 H) (c : Coord m l) :
    IntegrableOn (evidenceIntegrand M
      (fun u f => projectField M F (rawXiCov M κ u f) v c)) (Ioo 0 t) := by
  let V : ClockInterval H := ⟨v, hv⟩
  let K := fun u f => projectField M F (rawXiCov M κ u f) v c
  let W := covarianceVector Q.toMeasure ((pathCoordinateCLM V c).comp (fullObservationProjection M F hH))
  have hw : ∀ (s : ClockInterval H) j, W s j =
      projectField M (evidenceTests M F) K s (fullSourceCoord m l j) :=
    raw_covarianceVector_fullObservationProjection M κ F hH Q hQ h₂ V c
  have hL (s : ClockInterval H) : W s (fullSourceLikelihood m l) = K s M.likelihood := by
    simpa [projectField, evidenceTests] using hw s (fullSourceLikelihood m l)
  have hV (s : ClockInterval H) :
      W s (fullSourceLive F.likelihoodIndex) = liveProjection M K s M.likelihood := by
    simpa [projectField, evidenceTests, F.likelihood_eq] using hw s (fullSourceLive F.likelihoodIndex)
  let p := (sourceSlotPath (fullSourceLikelihood m l) W, sourceSlotPath (fullSourceLive F.likelihoodIndex) W)
  apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp
    ((continuous_evidencePathIntegrand hH p).intervalIntegrable 0 t)).congr_fun _ measurableSet_Ioo
  intro s hs
  let u : ClockInterval H := ⟨s, hs.1.le, hs.2.le.trans ht.2⟩
  change r s * (W (projIcc 0 H hH s) (fullSourceLikelihood m l) -
    W (projIcc 0 H hH s) (fullSourceLive F.likelihoodIndex)) = _
  rw [show projIcc 0 H hH s = u from projIcc_of_mem hH u.2, hL, hV]
  rfl

theorem rawJointCov_self_nonneg (t : ℝ) (ht : t ∈ Icc 0 H) (c : Coord m l) :
    0 ≤ rawJointCov M κ F t c t c := by
  let T : ClockInterval H := ⟨t, ht⟩
  let P := fullObservationProjection M F hH
  let ν := Q.map P
  have hν : MemLp id 2 ν.toMeasure :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable P.continuous.aemeasurable).mpr
      (h₂.continuousLinearMap_comp P)
  have hc := (covariance_pathCoordinate_eq hν T T c c).trans
    (raw_covEntry_fullObservationProjection M κ F hH Q hQ h₂ T T c c)
  rw [covariance_self (pathCoordinateCLM T c).continuous.aemeasurable] at hc
  exact hc ▸ variance_nonneg _ _

/-- Every raw covariance regularity field, using the source covariance
and its second moment. No positivity assumption on any contrast is needed. -/
theorem rawCovarianceRegular_of_source (hκ : 0 < κ) :
    RawCovarianceRegular M κ F H where
  surface := fun a ha _ hf bf => M.integrableOn_massShell ⟨a,ha⟩ hf bf.choose_spec
  surface_unit := surface_unit_of_model M
  birth := rawBirthCov_integrableOn M hκ H
  xi_positive_semidefinite := rawXiCov_positive_semidefinite M hκ H
  inner_evidence := raw_inner_evidence M hκ hH
  outer_evidence := raw_outer_evidence M κ F hH Q hQ h₂
  variance_nonneg := rawJointCov_self_nonneg M κ F hH Q hQ h₂

end Source
end ParticleReview
