module

public import BorelBirthBracket
import Mathlib.Probability.Moments.Variance

/-! # Deterministic variance sums for the birth array -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
namespace NestedSampling
variable {d : ℕ}

/-- The fluid variance of a bounded Borel test is between zero and B². -/
theorem fluidLiveVariance_bounds (M : Model d) {H : ℝ} (hH : 0 ≤ H) (s : ClockInterval H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    testCov (fluidLiveMean M s) f f ∈ Icc 0 (B^2) := by
  let μ := strictTrimProbability M (fluidRecordPath M hH s) (fluidCutoffPath H s)
    (fluidRecordPath_cut_mass M hH s)
  have he (u : Point d → ℝ) : fluidLiveMean M s u = ∫ x, u x ∂(μ : Measure _) :=
    (fluidRecordPath_integral_cut M hH s u).symm
  have hL : MemLp f 2 (μ : Measure _) := .of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  have hcov : testCov (fluidLiveMean M s) f f = variance f (μ : Measure _) := by
    rw [← covariance_self hL.aemeasurable, covariance_eq_sub hL hL]
    simp only [testCov, he]
    rfl
  rw [hcov]
  refine ⟨variance_nonneg _ _, (variance_le_expectation_sq hf.aestronglyMeasurable).trans ?_⟩
  apply (integral_mono ((hL.integrable_sq)) (integrable_const (B^2)) (fun x => ?_)).trans_eq (by simp)
  simpa using pow_le_pow_left₀ (abs_nonneg _) (hb x) 2

/-- If the normalized random bracket converges in probability and its cells
are approximated by deterministic cells in mean absolute error, their normalized
deterministic sum converges to the same limit. -/
theorem varianceSum_tendsto_of_bracket (D : SamplerData d) (K : ℕ → ℕ)
    (V : (n : ℕ) → ℕ → Noise D n → ℝ) (hV : ∀ n k, Integrable (V n k) (runLaw D n))
    (v : ℕ → ℕ → ℝ) {σ₂ : ℝ}
    (hprob : ∀ ε > 0, Tendsto (fun n => runLaw D n {ω | ε ≤
      |σ₂ - (∑ k ∈ Finset.range (K n), V n k ω) / population n|}) atTop (𝓝 0))
    (hL : Tendsto (fun n => (∑ k ∈ Finset.range (K n), ∫ ω,
      |V n k ω - v n k| ∂runLaw D n) / population n) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ k ∈ Finset.range (K n), v n k) / population n) atTop (𝓝 σ₂) := by
  let N := population
  have hN (n) : 0 < N n := by dsimp [N,population]; positivity
  let W n ω := (∑ k ∈ Finset.range (K n), V n k ω) / N n
  let S n := (∑ k ∈ Finset.range (K n), v n k) / N n
  let R n ω := (∑ k ∈ Finset.range (K n), |V n k ω - v n k|) / N n
  have hR (n) : Integrable (R n) (runLaw D n) := (integrable_finsetSum _ fun k _ =>
    ((hV n k).sub (integrable_const _)).abs).div_const _
  have hR0 (n ω) : 0 ≤ R n ω := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hN n).le
  have hW (n ω) : |W n ω - S n| ≤ R n ω := by
    dsimp [W,S,R]
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos (hN n)]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (hN n).le
  have hlim : Tendsto (fun n => ∫ ω, R n ω ∂runLaw D n) atTop (𝓝 0) := by
    have he n : (∫ ω, R n ω ∂runLaw D n) = (∑ k ∈ Finset.range (K n), ∫ ω,
        |V n k ω - v n k| ∂runLaw D n) / population n := by
      dsimp [R]
      rw [integral_div, integral_finsetSum _ fun k _ =>
        (show Integrable (fun ω => |V n k ω-v n k|) (runLaw D n) from
          ((hV n k).sub (integrable_const _)).abs)]
    simpa only [he] using hL
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/2
  have hη : 0 < η := half_pos hε
  have hP : Tendsto (fun n => (runLaw D n).real {ω | η ≤ |σ₂-W n ω|}) atTop (𝓝 0) := by
    simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hprob η hη)
  filter_upwards [hP.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    hlim.eventually_lt_const (half_pos hη)] with n hp hl
  let μ := runLaw D n
  let E := {ω | η ≤ |σ₂-W n ω|}
  let F := {ω | η ≤ R n ω}
  have hF := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hR0 n)) (hR n) η
  have hsmall : μ.real F < 1/2 := by change η * μ.real F ≤ _ at hF; nlinarith
  have hcover : E ∪ F ≠ univ := by
    intro he
    have h := measureReal_union_le (μ := μ) E F
    rw [he, probReal_univ] at h
    change μ.real E < 1/2 at hp
    linarith
  obtain ⟨ω,hω⟩ := Set.nonempty_compl.mpr hcover
  have h₁ : |σ₂-W n ω| < η := lt_of_not_ge (fun h => hω (Or.inl h))
  have h₂ : R n ω < η := lt_of_not_ge (fun h => hω (Or.inr h))
  rw [Real.dist_eq, abs_sub_comm]
  exact (abs_sub_le σ₂ (W n ω) (S n)).trans_lt ((add_lt_add h₁ ((hW n ω).trans_lt h₂)).trans_eq
    (add_halves ε))

end NestedSampling
