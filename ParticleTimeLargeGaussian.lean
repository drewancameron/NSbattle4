module

public import ParticleTimeLargeDiagonal
import all InitialBirthCLT
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Removing the independent Gaussian from a time projection

For a variable X the projection c X + G with independent centred Gaussian
noise of variance W has a phase factor, a scaled mean and an additive
variance term. Each of these operations is invertible for positive c,
including when W vanishes.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Filter Topology

namespace ParticleReview.Shrinking.TimeClosure

/-- Characteristic function at frequency s, mean and variance after the
affine projection with independent Gaussian noise. -/
def largeNoisyTest (P : Measure ℝ) (X : ℝ → ℝ) (c W s : ℝ) : ℂ × ℝ × ℝ :=
  (charFun (P.map X) (s*c) * (Real.exp (-(s^2/2)*W) : ℂ),
    c * (∫ y, X y ∂P), c^2 * variance X P + W)

theorem large_gaussian_test {c v W : ℝ} (hv : 0 ≤ v) (hW : 0 ≤ W) (s : ℝ) :
    largeTest (gaussianReal 0 (c^2*v + W).toNNReal) id s =
      largeNoisyTest (gaussianReal 0 v.toNNReal) id c W s := by
  have ht := add_nonneg (mul_nonneg (sq_nonneg c) hv) hW
  simp only [largeTest,largeNoisyTest,Measure.map_id,charFun_centered _ ht,
    charFun_centered _ hv,← Complex.ofReal_mul,← Real.exp_add,id_eq,integral_id_gaussianReal,
    mul_zero,variance_id_gaussianReal,Real.coe_toNNReal _ ht,Real.coe_toNNReal _ hv]
  rw [show -(s^2/2)*(c^2*v+W) = -((s*c)^2/2)*v + -(s^2/2)*W by ring]

private theorem second_of_variance {P : Measure ℝ} [IsProbabilityMeasure P]
    {X : ℝ → ℝ} (h : MemLp X 2 P) :
    (∫ y, X y ^ 2 ∂P) = variance X P + (∫ y, X y ∂P)^2 := by
  rw [variance_eq_sub h,sub_add_cancel]
  rfl

/-- Invert the characteristic function at s/c and remove the known
Gaussian variance exactly once. The second moments then follow from
the identity for the actual variance on every row. -/
theorem large_remove_noise {P : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (P n)]
    {X : ℕ → ℝ → ℝ} {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {c W : ℝ} (hc : 0 < c) (hX : ∀ n, MemLp (X n) 2 (P n)) (hQ : MemLp id 2 Q)
    (h : ∀ s : ℝ, Tendsto (fun n => largeNoisyTest (P n) (X n) c W s) atTop
      (𝓝 (largeNoisyTest Q id c W s))) :
    TendstoInDistribution X atTop id P Q ∧ TimeMoments P X Q id := by
  constructor
  · apply TendstoInDistribution.of_tendsto_charFun
      (fun n => (hX n).aestronglyMeasurable.aemeasurable) aemeasurable_id
    intro t
    let z : ℂ := (Real.exp (-((t/c)^2/2)*W) : ℂ)
    have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    unfold z at hz
    simpa only [largeNoisyTest,z,div_mul_cancel₀ _ hc.ne',mul_div_cancel_right₀ _ hz] using
      (h (t/c)).fst_nhds.div_const z
  · have hm : Tendsto (fun n => ∫ y, X n y ∂P n) atTop (𝓝 (∫ y, id y ∂Q)) := by
      simpa only [largeNoisyTest,mul_div_cancel_left₀ _ hc.ne'] using
        (h 0).snd_nhds.fst_nhds.div_const c
    have hv : Tendsto (fun n => variance (X n) (P n)) atTop (𝓝 (variance id Q)) := by
      have hc2 : c^2 ≠ 0 := (sq_pos_of_pos hc).ne'
      have h' := ((h 0).snd_nhds.snd_nhds.sub_const W).div_const (c^2)
      simp only [largeNoisyTest,add_sub_cancel_right] at h'
      rw [mul_div_cancel_left₀ _ hc2] at h'
      exact h'.congr fun n => mul_div_cancel_left₀ _ hc2
    refine ⟨Eventually.of_forall hX,hQ,hm,?_,hv⟩
    rw [second_of_variance hQ]
    exact (hv.add (hm.pow 2)).congr fun n => (second_of_variance (hX n)).symm

end ParticleReview.Shrinking.TimeClosure
