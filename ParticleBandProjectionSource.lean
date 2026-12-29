module

public import ParticleBandProportional
public import ParticleBandPhaseInitial
import all ParticleBandSourceGap
import all ParticleBandDiscount

/-! # The phase of a finite projection of strict cuts

The common denominator is √(Na). The birth response uses the right
endpoint k+1, while the proxy variance uses the weight before that birth.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d m : ℕ} (M : Model d) (x : Point d) (u w : Fin m → ℝ)

def bandProjectedSource (a : ℝ) (J n : ℕ) (ω : Noise M.toSamplerData n) :=
  ∑ i, w i * (sqrt (u i) * bandSource M x (u i * a) J n ω)

theorem bandProjectedSource_measurable (a : ℝ) (J n : ℕ) :
    Measurable (bandProjectedSource M x u w a J n) :=
  Finset.measurable_fun_sum _ fun _ _ =>
    ((source_measurable M x J _ n).const_mul _).const_mul _

theorem bandProjectedSource_eq (hu : ∀ i, u i ∈ Ioc (0:ℝ) 1)
    {a : ℝ} (ha : 0 < a) (J n : ℕ) (ω : Noise M.toSamplerData n) :
    bandProjectedSource M x u w a J n ω =
      (-bandResponse M x 0 * (∑ j : Label n, bandProjectedInitial M u w a (ω.1 j)) +
        ∑ k ∈ Finset.range (completed n J),
          -bandCoeff M x n (k+1) * bandProjectedBirth M u w a n k ω) /
            sqrt (population n * a) := by
  have hN : 0 < population n := by unfold population; positivity
  have he (i : Fin m) (y : ℝ) :
      sqrt (u i) * (y / sqrt (population n * (u i * a))) = y / sqrt (population n * a) := by
    simpa only [mul_div_cancel_right₀ _ ha.ne'] using
      scale_source (mul_pos (hu i).1 ha) ha hN y
  unfold bandProjectedSource bandSource bandProjectedInitial bandProjectedBirth
  simp only [he,← mul_div_assoc,← Finset.sum_div,mul_add,Finset.sum_add_distrib]
  congr 2 <;> simp only [Finset.mul_sum] <;> rw [Finset.sum_comm] <;>
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

def bandPhaseAngle (s a : ℝ) (n k : ℕ) :=
  s * -bandCoeff M x n (k+1) / sqrt (population n * a)

def bandPhaseProxy (a : ℝ) (n k : ℕ) :=
  bandProjectedVar u w * (a / remainingWeight n k)

theorem band_phase_source (hu : ∀ i, u i ∈ Ioc (0:ℝ) 1) {a : ℝ} (ha : 0 < a)
    (s : ℝ) (J n : ℕ) (ω : Noise M.toSamplerData n) :
    (∏ j : Label n, bandPhaseFactor M u w a (s * -bandResponse M x 0) n (ω.1 j)) *
      Complex.exp (((∑ k ∈ Finset.range (completed n J),
        bandPhaseAngle M x s a n k * bandProjectedBirth M u w a n k ω : ℝ)) * Complex.I) =
    Complex.exp ((s * bandProjectedSource M x u w a J n ω : ℝ) * Complex.I) := by
  simp only [bandPhaseFactor,← Complex.exp_sum,← Finset.sum_mul,← Complex.ofReal_sum,
    ← Complex.exp_add,← add_mul,← Complex.ofReal_add,bandProjectedSource_eq M x u w hu ha]
  congr 3
  rw [← Finset.mul_sum,← mul_div_assoc s,mul_add,add_div]
  congr 1
  · ring
  rw [Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by unfold bandPhaseAngle; ring

/-- The exponent of the future Gaussian factors at time zero omits the
initial cloud, which has its own characteristic factor. -/
theorem band_phase_proxy_limit {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (J : ℕ) (s : ℝ) :
    Tendsto (fun n => ∑ k ∈ Finset.range (completed n J),
      -(bandPhaseAngle M x s (a n) n k ^ 2 / 2) * bandPhaseProxy u w (a n) n k)
      atTop (𝓝 (-(s^2/2) * (bandVariance M x J - (bandResponse M x 0)^2) *
        bandProjectedVar u w)) := by
  have h := (((band_response_variance M x J).sub_const ((bandResponse M x 0)^2)).const_mul
    (-(s^2/2))).mul_const (bandProjectedVar u w)
  refine h.congr fun n => ?_
  rw [add_sub_cancel_left,Finset.sum_div,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hN : 0 < population n := by unfold population; positivity
  have hv : 0 < remainingWeight n k := exp_pos _
  have han := ha n
  rw [bandPhaseProxy,bandPhaseAngle,bandCoeff,div_pow (s * _),sq_sqrt (mul_pos hN han).le]
  field_simp

end ParticleReview.Shrinking
