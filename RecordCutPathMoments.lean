module

public import RecordCutRawCLT
public import RecordCutSupMoments
public import RecordCutEvaluationMoments
public import ObservationScale

/-! # Simultaneous record and cut laws and moments (G5.32, G5.65–69)

The raw and polygonal processes use the same continuous path law, including
every mixed moment and the uniform covariance kernels. Lists may contain
repetitions and can be empty.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace NestedSampling
variable {d m l a : ℕ} {H : ℝ}

/-- The seven challenge path moment requirements on a selected vector. -/
structure ProjectedPathMoments {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (H : ℝ) (P : (n : ℕ) → Measure (Ω n))
    (W : (n : ℕ) → Ω n → ℝ → Fin a → ℝ)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a))) (K : ℝ → Fin a → ℝ → Fin a → ℝ) : Prop
    extends EvaluationMoments H P W Q K where
  finiteRow : ∀ n j : ℕ, Integrable (fun ω => pathSup H (W n ω) ^ j) (P n)
  finiteLimit : ∀ j : ℕ, Integrable (fun w => pathSup H (pathValue w) ^ j) Q.toMeasure
  evenBound : ∀ k : ℕ, 0 < k → ∃ B : ℝ, ∀ n,
    (∫ ω, pathSup H (W n ω) ^ (2*k) ∂P n) ≤ B
  supMoments : ∀ j : ℕ, 0 < j → Tendsto
    (fun n => ∫ ω, pathSup H (W n ω) ^ j ∂P n) atTop
    (𝓝 (∫ w, pathSup H (pathValue w) ^ j ∂Q.toMeasure))

/-- Original observation scales for a deterministic coordinate selection. -/
structure ProjectedObservationMoments (M : Model d) (F : Tests M m l) (H : ℝ)
    (c : Fin a → Coord m l) : Prop where
  bias : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ i,
    Real.sqrt (population n) *
      |(∫ ω, observation M F n ω t (c i) ∂runLaw M.toSamplerData n) - centre M F t (c i)| < ε
  covariance : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H, ∀ i j,
    |population n * covEntry (runLaw M.toSamplerData n) (observation M F n) s (c i) t (c j) -
      limitCov M F s (c i) t (c j)| < ε

private theorem selected_covEntry {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → ℝ → ι → ℝ)
    (s : ℝ) (i : ι) (t : ℝ) (j : ι)
    (h1 : MemLp (fun ω => W ω s i) 2 μ) (h2 : MemLp (fun ω => W ω t j) 2 μ) :
    covEntry μ W s i t j = covariance (fun ω => W ω s i) (fun ω => W ω t j) μ :=
  (covariance_eq_sub h1 h2).symm

/-- G5.69 for a finite selection. The mixed products give the required
square integrability without imposing any additional row hypotheses. -/
theorem projectedObservationMoments_of_evaluations (M : Model d) (F : Tests M m l)
    (c : Fin a → Coord m l) (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (h : EvaluationMoments H (runLaw M.toSamplerData)
      (fun n ω t i => fluctuation M F n ω t (c i)) Q
      (fun s i t j => limitCov M F s (c i) t (c j))) :
    ProjectedObservationMoments M F H c := by
  have hY (n : ℕ) (t : ClockInterval H) (i : Fin a) :
      MemLp (fun ω => fluctuation M F n ω t (c i)) 2 (runLaw M.toSamplerData n) := by
    have h1 : Integrable (fun ω => fluctuation M F n ω t (c i)) (runLaw M.toSamplerData n) := by
      simpa [coordinateProduct] using (h.mixed 1 (fun _ => t) (fun _ => i)).1 n
    apply (memLp_two_iff_integrable_sq h1.aestronglyMeasurable).mpr
    simpa [coordinateProduct] using (h.mixed 2 (fun _ => t) (fun _ => i)).1 n
  have hX (n : ℕ) (t : ClockInterval H) (i : Fin a) :
      MemLp (fun ω => observation M F n ω t (c i)) 2 (runLaw M.toSamplerData n) := by
    have hN : 0 < population n := by unfold population; positivity
    convert ((hY n t i).const_mul (Real.sqrt (population n))⁻¹).add
      (memLp_const (centre M F t (c i))) using 1
    funext ω
    simp [Pi.add_apply, fluctuation, (Real.sqrt_pos.mpr hN).ne']
  constructor
  · intro ε hε
    filter_upwards [h.uniformMean ε hε] with n hn t i
    have hx := (hX n t i).integrable (by norm_num)
    simpa only [fluctuation, integral_const_mul, integral_sub hx (integrable_const _),
      integral_const, probReal_univ, one_smul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using hn t i
  · intro ε hε
    filter_upwards [h.uniformCov ε hε] with n hn s t i j
    have hs := hX n s i
    have ht := hX n t j
    have hN : 0 ≤ population n := by unfold population; positivity
    have hcov : |covEntry (runLaw M.toSamplerData n) (fluctuation M F n) s (c i) t (c j) -
        limitCov M F s (c i) t (c j)| < ε := hn s t i j
    rw [selected_covEntry _ _ _ _ _ _ (hY n s i) (hY n t j)] at hcov
    simp only [fluctuation, covariance_const_mul_left, covariance_const_mul_right,
      covariance_sub_const_left (hs.integrable (by norm_num)),
      covariance_sub_const_right (ht.integrable (by norm_num)), ← mul_assoc, Real.mul_self_sqrt hN] at hcov
    rwa [selected_covEntry _ _ _ _ _ _ hs ht]

/-- Both topologies, both moment families and every finite Gaussian
projection on a single path law for the selected coordinates. -/
structure ProjectedPathCLT (M : Model d) (F : Tests M m l) (H : ℝ)
    (c : Fin a → Coord m l) (Q : ProbabilityMeasure (LimitPaths H (Fin a))) : Prop where
  raw : J1Weak H (runLaw M.toSamplerData) Q.toMeasure
    (fun n ω t j => fluctuation M F n ω t (c j)) pathValue
  uniform : UniformWeak H (runLaw M.toSamplerData) Q.toMeasure
    (fun n ω t j => polygon H (n+2) (fluctuation M F n ω) t (c j)) pathValue
  covariance : ∀ s t : ClockInterval H, ∀ i j, covEntry Q.toMeasure pathValue s i t j =
    limitCov M F s (c i) t (c j)
  gaussian : ∀ (k : ℕ) (t : Fin k → ClockInterval H) (j : Fin k → Fin a) (b : Fin k → ℝ),
    let q := ∑ r, ∑ s, b r * b s * limitCov M F (t r) (c (j r)) (t s) (c (j s))
    0 ≤ q ∧ Q.toMeasure.map (fun w => ∑ r, b r * w (t r) (j r)) = gaussianReal 0 q.toNNReal
  rawMoments : ProjectedPathMoments H (runLaw M.toSamplerData)
    (fun n ω t j => fluctuation M F n ω t (c j)) Q (fun s i t j => limitCov M F s (c i) t (c j))
  polygonMoments : ProjectedPathMoments H (runLaw M.toSamplerData)
    (fun n ω t j => polygon H (n+2) (fluctuation M F n ω) t (c j)) Q
    (fun s i t j => limitCov M F s (c i) t (c j))
  observations : ProjectedObservationMoments M F H c

/-- G5.32 and G5.65–69 on every finite record and moving-cut list.
The polygon is the projection of the challenge polygon, including its
final observation even when NH is nonintegral. -/
theorem recordCut_joint_path_clt_with_moments (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (i : Fin a → Fin m ⊕ Fin l) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      ProjectedPathCLT M F H (recordCutCoord ∘ i) Q := by
  obtain ⟨Q, hQ, hL⟩ := recordCutPolygonPath_clt M F hH i
  obtain ⟨hr, hp⟩ := recordCut_evaluationMoments M F hH i Q hQ hL
  have hb := recordCut_pathSup_integral_pow M F hH i
  have hs := recordCut_pathSup_moments M F hH i Q hQ
  refine ⟨Q, recordCut_raw_j1Weak_of_polygon M F hH i Q hQ, ?_,
    covEntry_of_recordCut_evaluations M F i Q hL,
    fun _ => gaussian_linear_of_recordCut_evaluations M F i Q hL,
    ⟨hr, fun n j => ((hb j).choose_spec n).1.1, fun j => (hs j).1,
      fun k _ => ⟨_, fun n => ((hb (2*k)).choose_spec n).1.2⟩, fun j _ => (hs j).2.1⟩,
    ⟨hp, fun n j => ((hb j).choose_spec n).2.1, fun j => (hs j).1,
      fun k _ => ⟨_, fun n => ((hb (2*k)).choose_spec n).2.2⟩, fun j _ => (hs j).2.2⟩,
    projectedObservationMoments_of_evaluations M F (recordCutCoord ∘ i) Q hr⟩
  refine ⟨fun n ω => ContinuousMap.pi (fun j => recordCutPolygonPath M F n H (i j) ω),
    id, fun _ => ae_of_all _ fun _ _ => rfl, ae_of_all _ fun w t => ?_,
    inferInstance, inferInstance, hQ⟩
  simp [pathValue, t.2]

end NestedSampling
