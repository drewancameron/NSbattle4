module

public import InitialObservationCLT
import EvidenceCentre
import Mathlib.Topology.Sequences
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # The Gaussian path law on the singleton time horizon -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace NestedSampling
variable {d m l : ℕ}

private def zeroClock : ClockInterval 0 := ⟨0, le_rfl, le_rfl⟩

private theorem eq_zeroClock (t : ClockInterval 0) : t = zeroClock :=
  Subtype.ext (le_antisymm t.2.2 t.2.1)

def constInitialPath {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) : LimitPaths 0 ι :=
  ContinuousMap.const _ x.ofLp

theorem continuous_constInitialPath {ι : Type*} [Fintype ι] :
    Continuous (constInitialPath (ι := ι)) :=
  ContinuousMap.continuous_const'.comp (PiLp.continuous_ofLp 2 _)

/-- Canonical Gaussian probability on continuous paths on the singleton interval. -/
def initialGaussianPathLaw (M : Model d) (F : Tests M m l) :
    ProbabilityMeasure (LimitPaths 0 (Coord m l)) :=
  ⟨(multivariateGaussian 0 (initialTestCov M.toSamplerData (initialObservationTest M F))).map
    constInitialPath, (Measure.isProbabilityMeasure_map_iff continuous_constInitialPath.measurable.aemeasurable).mpr inferInstance⟩

private def constInitialDPath {ι : Type*} (x : ι → ℝ) : DPath 0 ι where
  val := fun _ => x
  rightContinuous := fun _ => continuousWithinAt_const
  leftLimit := fun _ => ⟨x, tendsto_const_nhds⟩

private theorem continuous_constInitialDPath {ι : Type*} [Fintype ι] :
    Continuous (constInitialDPath (ι := ι)) := by
  apply SeqContinuous.continuous
  intro s x hs
  apply J1Sequence.tendsto
  refine ⟨fun _ => OrderIso.refl _, ?_, hs.tendstoUniformly_const⟩
  intro u hu
  exact Eventually.of_forall fun _ t => refl_mem_uniformity hu

private theorem initial_path_tendsto (M : Model d) (F : Tests M m l) :
    TendstoInDistribution
      (fun n ω => ContinuousMap.const (ClockInterval 0) (fluctuation M F n ω 0))
      atTop id (runLaw M.toSamplerData) (initialGaussianPathLaw M F).toMeasure := by
  have h := (initial_observation_clt M F).continuous_comp
    (ContinuousMap.continuous_const' (X := ClockInterval 0))
  refine ⟨h.forall_aemeasurable, aemeasurable_id, ?_⟩
  simpa only [Measure.map_id, initialGaussianPathLaw, ProbabilityMeasure.coe_mk,
    constInitialPath, Function.comp_def] using! h.tendsto

/-- The polygon path law at horizon zero, including all coordinates, with the
continuous-path representative required by the joint theorem. -/
theorem initial_polygon_uniformWeak (M : Model d) (F : Tests M m l) :
    UniformWeak 0 (runLaw M.toSamplerData) (initialGaussianPathLaw M F).toMeasure
      (fun n ω => polygon 0 (n+2) (fluctuation M F n ω)) pathValue := by
  refine ⟨fun n ω => ContinuousMap.const _ (fluctuation M F n ω 0), id, ?_, ?_,
    inferInstance, inferInstance, initial_path_tendsto M F⟩
  · intro n
    exact ae_of_all _ fun ω t => by rw [eq_zeroClock t]; simp [zeroClock, polygon]
  · exact ae_of_all _ fun w t => by rw [eq_zeroClock t]; simp [zeroClock, pathValue]

/-- Raw-path convergence on the singleton horizon in the common-time-change
topology, to the same probability as the polygon. -/
theorem initial_raw_j1Weak (M : Model d) (F : Tests M m l) :
    J1Weak 0 (runLaw M.toSamplerData) (initialGaussianPathLaw M F).toMeasure
      (fluctuation M F) pathValue := by
  let g (w : LimitPaths 0 (Coord m l)) := constInitialDPath (w zeroClock)
  have hg : Continuous g := continuous_constInitialDPath.comp (continuous_eval_const _)
  refine ⟨fun n ω => constInitialDPath (fluctuation M F n ω 0), g, ?_, ?_,
    inferInstance, inferInstance, (initial_path_tendsto M F).continuous_comp hg⟩
  · intro n
    exact ae_of_all _ fun ω t => by rw [eq_zeroClock t]; rfl
  · exact ae_of_all _ fun w t => by rw [eq_zeroClock t]; simp [g, constInitialDPath, pathValue, zeroClock]

private theorem gaussian_initial_linear_form {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {k : ℕ} (c : Fin k → ι) (a : Fin k → ℝ) :
    let q := ∑ i, ∑ j, a i * a j * S (c i) (c j)
    0 ≤ q ∧ (multivariateGaussian 0 S).map (fun x => ∑ i, a i * x (c i)) =
      gaussianReal 0 q.toNNReal := by
  let μ := multivariateGaussian 0 S
  let L : StrongDual ℝ (EuclideanSpace ℝ ι) := ∑ i, a i • EuclideanSpace.proj (c i)
  have hL (x : EuclideanSpace ℝ ι) : L x = ∑ i, a i * x (c i) := by
    simp [L, sum_apply, smul_eq_mul]
  have hv : variance (fun x : EuclideanSpace ℝ ι => ∑ i, a i * x (c i)) μ =
      ∑ i, ∑ j, a i * a j * S (c i) (c j) := by
    have hlp (i : Fin k) : MemLp (fun x : EuclideanSpace ℝ ι => x (c i)) 2 μ :=
      IsGaussian.memLp_dual μ (EuclideanSpace.proj (c i)) 2 (by norm_num)
    rw [variance_fun_sum (fun i => (hlp i).const_mul (a i))]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_eval_multivariateGaussian hS, mul_assoc]
  refine ⟨hv ▸ variance_nonneg _ _, ?_⟩
  change μ.map _ = _
  rw [← funext hL, IsGaussian.map_eq_gaussianReal, L.integral_comp_id_comm IsGaussian.integrable_id]
  simp only [μ, integral_id_multivariateGaussian, map_zero]
  rw [← hv, ← funext hL]

/-- The singleton-horizon law satisfies both the covariance and every scalar
Gaussian projection clause of the path-law specification. -/
theorem initial_gaussianPathLaw (M : Model d) (F : Tests M m l) :
    GaussianPathLaw M F 0 (initialGaussianPathLaw M F) := by
  let S := initialTestCov M.toSamplerData (initialObservationTest M F)
  let μ := multivariateGaussian 0 S
  have hS : S.PosSemidef := initialTestCov_posSemidef _ (initialObservationTest_memLp M F)
  have hmap : (initialGaussianPathLaw M F).toMeasure = μ.map constInitialPath := rfl
  have hentry (i j : Coord m l) : S i j = limitCov M F 0 i 0 j :=
    initial_observation_cov_eq_limitCov M F i j
  have hzero : (zeroClock : ℝ) = 0 := rfl
  have hev (i : Coord m l) : Measurable (fun w : LimitPaths 0 (Coord m l) => w zeroClock i) := by
    have h : Continuous (fun w : LimitPaths 0 (Coord m l) => w zeroClock) :=
      continuous_eval_const _
    exact ((continuous_apply i).comp h).measurable
  have hval (w : LimitPaths 0 (Coord m l)) : pathValue w 0 = w zeroClock :=
    dite_eq_left (show (0 : ℝ) ∈ Icc 0 0 from ⟨le_rfl, le_rfl⟩)
  constructor
  · intro s t i j
    rw [eq_zeroClock s, eq_zeroClock t]
    have hlp (i : Coord m l) : MemLp (fun x : EuclideanSpace ℝ (Coord m l) => x i) 2 μ :=
      IsGaussian.memLp_dual μ (EuclideanSpace.proj i) 2 (by norm_num)
    simp only [covEntry, hzero, hval, hmap]
    have hm : Measurable (fun w : LimitPaths 0 (Coord m l) => w zeroClock i * w zeroClock j) :=
      (hev i).mul (hev j)
    rw [integral_map (μ := μ) continuous_constInitialPath.measurable.aemeasurable hm.aestronglyMeasurable,
      integral_map continuous_constInitialPath.measurable.aemeasurable (hev i).aestronglyMeasurable,
      integral_map continuous_constInitialPath.measurable.aemeasurable (hev j).aestronglyMeasurable]
    exact (covariance_eq_sub (hlp i) (hlp j)).symm.trans
      ((covariance_eval_multivariateGaussian hS i j).trans (hentry i j))
  · intro k t c a
    have ht (i : Fin k) : t i = zeroClock := eq_zeroClock _
    simp only [ht, hzero, ← hentry, hmap]
    have hm : Measurable (fun w : LimitPaths 0 (Coord m l) => ∑ i, a i * w zeroClock (c i)) :=
      Finset.measurable_sum _ fun i _ => (hev (c i)).const_mul _
    rw [Measure.map_map hm continuous_constInitialPath.measurable]
    exact gaussian_initial_linear_form hS c a

/-- The augmented dead, remainder and total coordinates also converge jointly
to their prescribed projections under the same singleton-horizon law. -/
theorem initial_withEvidence_j1Weak (M : Model d) (F : Tests M m l) :
    J1Weak 0 (runLaw M.toSamplerData) (initialGaussianPathLaw M F).toMeasure
      (withEvidence M F) (withEvidenceLimit M F) := by
  let extend (x : Coord m l → ℝ) : Coord m l ⊕ EvidencePart → ℝ
    | .inl c => x c
    | .inr .dead => x .evidence - x (.live F.likelihoodIndex)
    | .inr .remainder => x (.live F.likelihoodIndex)
    | .inr .total => x .evidence
  have hc : Continuous extend := by
    apply continuous_pi
    intro i
    cases i with
    | inl c => exact continuous_apply _
    | inr c => cases c <;> first | exact continuous_apply _ | exact (continuous_apply _).sub (continuous_apply _)
  let g (w : LimitPaths 0 (Coord m l)) := constInitialDPath (extend (w zeroClock))
  have hg : Continuous g := continuous_constInitialDPath.comp (hc.comp (continuous_eval_const _))
  refine ⟨fun n ω => constInitialDPath (extend (fluctuation M F n ω 0)), g, ?_, ?_,
    inferInstance, inferInstance, (initial_path_tendsto M F).continuous_comp hg⟩
  · intro n
    refine ae_of_all _ fun ω t => ?_
    rw [eq_zeroClock t]
    funext c
    cases c with
    | inl c => rfl
    | inr c =>
      have hd : deadCentre M 0 = 0 := by
        have h := deadCentre_add_remainderCentre M 0
        rwa [remainderCentre_zero, add_eq_right] at h
      have hl : fluctuation M F n ω 0 (.live F.likelihoodIndex) = fluctuation M F n ω 0 .evidence := by
        simp [fluctuation, observation, centre, completed, F.likelihood_eq, total_zero, fluidLiveMean,
          cutTest, M.mass_lt_one, r, Model.evidence]
        exact Or.inl rfl
      cases c with
      | total => rfl
      | dead => simp [extend, constInitialDPath, zeroClock, withEvidence, hl, completed, deadSum, hd]
      | remainder =>
        change fluctuation M F n ω 0 (.live F.likelihoodIndex) = _
        rw [hl]
        simp [zeroClock, withEvidence, fluctuation, observation, centre, completed,
          total_zero, liveRemainder, remainingWeight, remainderCentre_zero]
  · refine ae_of_all _ fun w t => ?_
    rw [eq_zeroClock t]
    funext c
    cases c with
    | inl c => simp [g, constInitialDPath, extend, withEvidenceLimit, pathValue, zeroClock]
    | inr c => cases c <;> simp [g, constInitialDPath, extend, withEvidenceLimit, pathValue, zeroClock, r]

end NestedSampling
