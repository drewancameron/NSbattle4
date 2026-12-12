module

public import InitialPathCLT
public import InitialRawMoments
public import WeakMomentConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Path moments of the initial Gaussian law -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace NestedSampling
variable {d m l : ℕ}

private theorem singleton_time (t : ClockInterval 0) : (t : ℝ) = 0 :=
  le_antisymm t.2.2 t.2.1

private theorem pathSup_zero {ι : Type*} [Fintype ι] (w : ℝ → ι → ℝ) :
    pathSup 0 w = ‖w 0‖ := by
  let : Nonempty (ClockInterval 0) := ⟨⟨0, le_rfl, le_rfl⟩⟩
  simp only [pathSup, singleton_time, ciSup_const]

private theorem continuous_pathValue_zero {ι : Type*} [Fintype ι] :
    Continuous (fun w : LimitPaths 0 ι => pathValue w 0) := by
  simpa only [pathValue, dite_eq_left (show (0 : ℝ) ∈ Icc 0 0 from ⟨le_rfl, le_rfl⟩)] using
    (continuous_eval_const (⟨0, le_rfl, le_rfl⟩ : ClockInterval 0) :
      Continuous (fun w : LimitPaths 0 ι => w ⟨0, le_rfl, le_rfl⟩))

private theorem initial_limit_integral (M : Model d) (F : Tests M m l)
    {g : (Coord m l → ℝ) → ℝ} (hg : Continuous g) :
    (∫ w, g (pathValue w 0) ∂(initialGaussianPathLaw M F).toMeasure) =
      ∫ x, g (WithLp.ofLp x) ∂multivariateGaussian 0
        (initialTestCov M.toSamplerData (initialObservationTest M F)) := by
  change (∫ w, g (pathValue w 0) ∂Measure.map constInitialPath _) = _
  have hm : Measurable (fun w : LimitPaths 0 (Coord m l) => g (pathValue w 0)) :=
    (hg.comp continuous_pathValue_zero).measurable
  rw [integral_map continuous_constInitialPath.measurable.aemeasurable hm.aestronglyMeasurable]
  simp [constInitialPath, pathValue]

/-- At time zero, uniform norm moments and the vector CLT control every
continuous test bounded in absolute value by a power of the observation norm. -/
theorem initial_test_moments (M : Model d) (F : Tests M m l)
    (j : ℕ) (g : (Coord m l → ℝ) → ℝ) (hg : Continuous g) (hb : ∀ x, |g x| ≤ ‖x‖ ^ j) :
    (∀ n, Integrable (fun ω => g (fluctuation M F n ω 0)) (runLaw M.toSamplerData n)) ∧
    Integrable (fun w => g (pathValue w 0)) (initialGaussianPathLaw M F).toMeasure ∧
    Tendsto (fun n => ∫ ω, g (fluctuation M F n ω 0) ∂runLaw M.toSamplerData n) atTop
      (𝓝 (∫ w, g (pathValue w 0) ∂(initialGaussianPathLaw M F).toMeasure)) := by
  let S := initialTestCov M.toSamplerData (initialObservationTest M F)
  let μ := multivariateGaussian 0 S
  let Z (x : EuclideanSpace ℝ (Coord m l)) := g x.ofLp
  let X (n : ℕ) (ω : Noise M.toSamplerData n) := g (fluctuation M F n ω 0)
  have h := (initial_observation_clt M F).continuous_comp hg
  have hX n : AEMeasurable (X n) (runLaw M.toSamplerData n) := h.forall_aemeasurable n
  have hZ : AEMeasurable Z μ := h.aemeasurable_limit
  have hpi (x : EuclideanSpace ℝ (Coord m l)) : ‖x.ofLp‖ ≤ ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (PiLp.norm_apply_le x)
  have hz (x : EuclideanSpace ℝ (Coord m l)) : |Z x| ≤ ‖x‖ ^ j :=
    (hb _).trans (pow_le_pow_left₀ (norm_nonneg _) (hpi x) _)
  have hG (k : ℕ) : Integrable (fun x : EuclideanSpace ℝ (Coord m l) => ‖x‖ ^ k) μ :=
    (IsGaussian.memLp_id μ k (by simp)).integrable_norm_pow'
  obtain ⟨_, h₁⟩ := initial_fluctuation_norm_moments M F j
  obtain ⟨B, h₂⟩ := initial_fluctuation_norm_moments M F (j*2)
  have hi n : Integrable (X n) (runLaw M.toSamplerData n) :=
    (h₁ n).1.mono' (hX n).aestronglyMeasurable (ae_of_all _ fun ω => hb _)
  have hlim : Integrable Z μ := (hG j).mono' hZ.aestronglyMeasurable (ae_of_all _ hz)
  have sqbound {a b : ℝ} (h' : |a| ≤ b ^ j) : ‖a ^ 2‖ ≤ b ^ (j*2) := by
    rw [Real.norm_eq_abs, abs_pow, pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) h' _
  have hs n : Integrable (fun ω => X n ω ^ 2) (runLaw M.toSamplerData n) :=
    (h₂ n).1.mono' ((hX n).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => sqbound (hb (fluctuation M F n ω 0)))
  have hz₂ : Integrable (fun x => Z x ^ 2) μ :=
    (hG (j*2)).mono' (hZ.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => sqbound (hz x))
  refine ⟨hi, ?_, ?_⟩
  · change Integrable _ (Measure.map constInitialPath μ)
    apply (integrable_map_measure (hg.comp continuous_pathValue_zero).measurable.aestronglyMeasurable
      continuous_constInitialPath.measurable.aemeasurable).mpr
    simpa [Function.comp_def, constInitialPath, pathValue, Z] using hlim
  · rw [initial_limit_integral M F hg]
    apply tendsto_integral_of_dist_and_sq_bound h hi hlim hs hz₂ (B := B)
    intro n
    apply (integral_mono (hs n) (h₂ n).1 ?_).trans (h₂ n).2
    exact fun ω => (le_abs_self _).trans (sqbound (hb (fluctuation M F n ω 0)))

private theorem initial_limit_mean_zero (M : Model d) (F : Tests M m l) (i : Coord m l) :
    (∫ w, pathValue w 0 i ∂(initialGaussianPathLaw M F).toMeasure) = 0 := by
  rw [initial_limit_integral M F (continuous_apply i)]
  let L := EuclideanSpace.proj (𝕜 := ℝ) (ι := Coord m l) i
  change (∫ x, L x ∂multivariateGaussian 0 _) = 0
  rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian, map_zero]

/-- Every path-moment clause holds under the canonical singleton-horizon law,
including mixed moments and uniform means and covariances for all coordinates. -/
theorem initial_raw_pathMoments (M : Model d) (F : Tests M m l) :
    PathMoments M F 0 (fluctuation M F) (initialGaussianPathLaw M F) := by
  have hnorm (j : ℕ) := initial_test_moments M F j (fun x => ‖x‖ ^ j)
    (continuous_norm.pow _) (fun x => (abs_of_nonneg (pow_nonneg (norm_nonneg x) j)).le)
  have hmean (i : Coord m l) := (initial_test_moments M F 1 (fun x => x i)
    (continuous_apply i) (fun x => (norm_le_pi_norm x i).trans_eq (pow_one _).symm)).2.2
  have hpair (i j : Coord m l) := (initial_test_moments M F 2 (fun x => x i * x j)
    ((continuous_apply i).mul (continuous_apply j)) (fun x => by
      rw [abs_mul, pow_two]
      exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm x j) (abs_nonneg _) (norm_nonneg _))).2.2
  refine ⟨fun n j => ?_, fun j => ?_, fun k _ => ?_, fun j _ => ?_, fun k t c => ?_,
    fun ε hε => ?_, fun ε hε => ?_⟩
  · simpa only [pathSup_zero] using (hnorm j).1 n
  · simpa only [pathSup_zero] using (hnorm j).2.1
  · simpa only [pathSup_zero] using (initial_fluctuation_norm_moments M F (2*k)).imp
      (fun _ h n => (h n).2)
  · simpa only [pathSup_zero] using (hnorm j).2.2
  · let g (x : Coord m l → ℝ) := ∏ i : Fin k, x (c i)
    have hg : Continuous g := continuous_finsetProd _ fun i _ => continuous_apply (c i)
    have hb (x : Coord m l → ℝ) : |g x| ≤ ‖x‖ ^ k := by
      change |∏ i : Fin k, x (c i)| ≤ _
      rw [Finset.abs_prod]
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (Finset.prod_le_prod₀ (s := Finset.univ) (fun (i : Fin k) _ => abs_nonneg (x (c i)))
          (fun i _ => norm_le_pi_norm x (c i)))
    simpa only [coordinateProduct, singleton_time, g] using initial_test_moments M F k g hg hb
  · have he (c : Coord m l) := Metric.tendsto_nhds.mp (hmean c) ε hε
    filter_upwards [eventually_all.mpr he] with n hn t c
    simpa only [singleton_time, initial_limit_mean_zero, Real.dist_eq, sub_zero] using hn c
  · let t₀ : ClockInterval 0 := ⟨0, le_rfl, le_rfl⟩
    have he (i j : Coord m l) := Metric.tendsto_nhds.mp
      ((hpair i j).sub ((hmean i).mul (hmean j))) ε hε
    have hcov (i j : Coord m l) := (initial_gaussianPathLaw M F).1 t₀ t₀ i j
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (he i)] with n hn s t i j
    simp only [singleton_time]
    rw [← hcov i j]
    simpa only [covEntry, t₀, Real.dist_eq] using hn i j

end NestedSampling
