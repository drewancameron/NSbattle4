module

public import ParticleRawJointDefs
public import Mathlib.Probability.Moments.Covariance

/-! # Mean and covariance of raw adaptive observations on the original scale

The centred path moments give the bias on the scale √N and the actual
covariance on the scale N, uniformly over both times in the closed horizon.
The covariance uses `covEntry`, as in the original statement. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling

namespace ParticleReview
variable {d m l : ℕ} {M : Model d} {A : AdaptiveRule M} {κ H : ℝ} {F : Tests M m l}
    {ν : ProbabilityMeasure (LimitPaths H (Coord m l))}

/-- The one-factor and repeated two-factor products of a fixed coordinate give its
row measurability and square integrability under the row law. -/
theorem RawJointPathMoments.memLp_two_coordinate
    {W : (n : ℕ) → Noise M.toSamplerData n → ℝ → Coord m l → ℝ}
    (h : RawJointPathMoments M κ F H W ν) (n : ℕ) (t : ClockInterval H) (c : Coord m l) :
    MemLp (fun ω => W n ω t c) 2 (runLaw M.toSamplerData n) := by
  have h1 : Integrable (fun ω => W n ω t c) (runLaw M.toSamplerData n) := by
    simpa [coordinateProduct] using (h.mixed 1 (fun _ => t) (fun _ => c)).1 n
  apply (memLp_two_iff_integrable_sq h1.aestronglyMeasurable).mpr
  simpa [coordinateProduct] using (h.mixed 2 (fun _ => t) (fun _ => c)).1 n

private theorem memLp_observe (h : RawJointPathMoments M κ F H (A.scaled F) ν)
    (n : ℕ) (t : ClockInterval H) (c : Coord m l) :
    MemLp (fun ω => A.observe F n ω t c) 2 (runLaw M.toSamplerData n) := by
  have hN : 0 < population n := by unfold population; positivity
  have hY := h.memLp_two_coordinate n t c
  have hsum := (hY.const_mul (Real.sqrt (population n))⁻¹).add
    (memLp_const (centre M F t c))
  convert hsum using 1
  funext ω
  simp [Pi.add_apply, AdaptiveRule.scaled, (Real.sqrt_pos.mpr hN).ne']

private theorem covEntry_eq_covariance {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → ℝ → ι → ℝ)
    (s : ℝ) (i : ι) (t : ℝ) (j : ι)
    (h1 : MemLp (fun ω => W ω s i) 2 μ) (h2 : MemLp (fun ω => W ω t j) 2 μ) :
    covEntry μ W s i t j = covariance (fun ω => W ω s i) (fun ω => W ω t j) μ :=
  (covariance_eq_sub h1 h2).symm

/-- The mean and covariance bounds for the centred adaptive path imply the bounds
for the observations of the same run, with the exact factors √N and N. -/
theorem rawObservationLimits_of_moments
    (h : RawJointPathMoments M κ F H (A.scaled F) ν) : RawObservationLimits A κ F H := by
  constructor
  · intro ε hε
    filter_upwards [h.uniformMean ε hε] with n hn
    intro t c
    have hx := (memLp_observe h n t c).integrable (by norm_num)
    simpa only [AdaptiveRule.scaled, integral_const_mul, integral_sub hx (integrable_const _),
      integral_const, probReal_univ, one_smul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      using hn t c
  · intro ε hε
    filter_upwards [h.uniformCov ε hε] with n hn
    intro s t i j
    have hs := memLp_observe h n s i
    have ht := memLp_observe h n t j
    have hN : 0 ≤ population n := by unfold population; positivity
    have hcov := hn s t i j
    rw [covEntry_eq_covariance _ _ _ _ _ _ (h.memLp_two_coordinate n s i)
      (h.memLp_two_coordinate n t j)] at hcov
    simp only [AdaptiveRule.scaled, covariance_const_mul_left, covariance_const_mul_right,
      covariance_sub_const_left (hs.integrable (by norm_num)),
      covariance_sub_const_right (ht.integrable (by norm_num)), ← mul_assoc,
      Real.mul_self_sqrt hN] at hcov
    rwa [covEntry_eq_covariance _ _ _ _ _ _ hs ht]

end ParticleReview
