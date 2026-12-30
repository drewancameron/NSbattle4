module

public import ParticleAdaptiveMarkedTime
public import ParticlePayoff
import PosteriorStudentization
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Adaptive posterior ratios at a common random index

The numerator and denominator use the same adaptive stream, deletion
weights and post-replacement remainder. The centred mark absorbs the
numerator and denominator fluctuations into a single signed total. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Filter Topology
namespace ParticleReview

variable {d : ℕ} {f : Point d → ℝ} {B : ℝ}

namespace PositivePayoff
variable (g : PositivePayoff d) (M : Model d)

theorem mean_pos : 0 < g.mean M := by
  rw [mean, integral_pos_iff_support_of_nonneg (fun x => (g.pos x).le) (g.integrable M),
    show Function.support g.value = Set.univ from Set.eq_univ_of_forall fun x => (g.pos x).ne',
    measure_univ]
  exact zero_lt_one

def posteriorMean (f : Point d → ℝ) : ℝ :=
  (∫ x, g.value x * f x ∂M.prior) / g.mean M

def posteriorMark (f : Point d → ℝ) (x : Point d) : ℝ :=
  g.value x * (f x - g.posteriorMean M f)

theorem measurable_posteriorMark (hf : Measurable f) : Measurable (g.posteriorMark M f) :=
  g.measurable.mul (hf.sub_const _)

theorem posteriorMark_bound (hb : ∀ x, |f x| ≤ B) (x : Point d) :
    |g.posteriorMark M f x| ≤ g.bound * (B + |g.posteriorMean M f|) := by
  rw [posteriorMark, abs_mul]
  exact mul_le_mul (g.bounded x) ((abs_sub ..).trans (add_le_add_left (hb x) _))
    (abs_nonneg _) g.bound_pos.le

theorem posteriorMark_integral (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    ∫ x, g.posteriorMark M f x ∂M.prior = 0 := by
  have hi : Integrable (fun x => g.value x * f x) M.prior :=
    Integrable.of_bound (g.measurable.mul hf).aestronglyMeasurable (g.bound * B)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (g.bounded x) (hb x) (abs_nonneg _) g.bound_pos.le)
  simp only [posteriorMark, mul_sub]
  rw [integral_sub hi ((g.integrable M).mul_const _), integral_mul_const, posteriorMean,
    ← mean, mul_div_cancel₀ _ (g.mean_pos M).ne', sub_self]

end PositivePayoff

namespace AdaptiveRule
variable {M : Model d} (A : AdaptiveRule M) (g : PositivePayoff d)

/-- Completed weighted posterior mean at index k, with initialization at zero. -/
def markedPosterior (f : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  A.markedTotal n ω k (fun x => g.value x * f x) / A.markedTotal n ω k g.value

theorem markedTotal_pos (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    0 < A.markedTotal n ω k g.value := by
  apply add_pos_of_nonneg_of_pos
  · exact Finset.sum_nonneg fun i _ => (mul_pos (eventWeight_succ_pos n i) (g.pos _)).le
  · exact mul_pos (Real.exp_pos _) (div_pos
      (Finset.sum_pos (fun i _ => g.pos _) Finset.univ_nonempty) (by positivity))

theorem measurable_markedPosterior_index (hf : Measurable f)
    (K : ∀ n, Noise M.toSamplerData n → ℕ) (hK : ∀ n, Measurable (K n)) (n : ℕ) :
    Measurable (fun ω => A.markedPosterior g f n ω (K n ω)) :=
  (A.measurable_markedTotal_index (g.measurable.mul hf) K hK n).div
    (A.measurable_markedTotal_index g.measurable K hK n)

theorem markedTotal_posteriorMark (f : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    A.markedTotal n ω k (g.posteriorMark M f) =
      A.markedTotal n ω k (fun x => g.value x * f x) -
        g.posteriorMean M f * A.markedTotal n ω k g.value := by
  have h (x : Point d) : g.posteriorMark M f x =
      g.value x * f x - g.posteriorMean M f * g.value x := by
    unfold PositivePayoff.posteriorMark
    ring
  have hd (i : ℕ) : eventWeight n (i+1) * g.posteriorMark M f (A.deleted n ω (i+1)) =
      eventWeight n (i+1) * (g.value (A.deleted n ω (i+1)) * f (A.deleted n ω (i+1))) -
        g.posteriorMean M f * (eventWeight n (i+1) * g.value (A.deleted n ω (i+1))) := by
    rw [h]
    ring
  simp only [markedTotal, markedDeadSum, liveMean, ↓hd, h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem markedPosterior_sub (f : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    A.markedPosterior g f n ω k - g.posteriorMean M f =
      A.markedTotal n ω k (g.posteriorMark M f) / A.markedTotal n ω k g.value := by
  rw [markedPosterior, markedTotal_posteriorMark, sub_div,
    mul_div_cancel_right₀ _ (A.markedTotal_pos g n ω k).ne']

/-- The denominator CLT gives consistency at the same index as the
contrast. Independence and a positive lower bound on the payoff are
unnecessary. Zero limiting contrast variance is allowed. -/
theorem markedPosterior_clt (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (K : ∀ n, Noise M.toSamplerData n → ℕ) (hK : ∀ n, Measurable (K n)) {v w : ℝ}
    (hcontrast : TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (A.markedTotal n ω (K n ω) (g.posteriorMark M f) - ∫ x, g.posteriorMark M f x ∂M.prior))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 v.toNNReal))
    (hden : TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (A.markedTotal n ω (K n ω) g.value - g.mean M))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 w.toNNReal)) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (A.markedPosterior g f n ω (K n ω) - g.posteriorMean M f))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 (v / (g.mean M) ^ 2).toNNReal) := by
  have hz := PosteriorConsistent.of_clt (A.measurable_markedTotal_index g.measurable K hK) hden
  have hi := hz.inv (g.mean_pos M).ne'
  have h := continuous_comp_slutsky_rows (g := fun p : ℝ × ℝ => p.1 * p.2)
    (by fun_prop) hcontrast hi.meas hi.tends
  have hs : (gaussianReal 0 v.toNNReal).map (· * (g.mean M)⁻¹) =
      gaussianReal 0 (v / (g.mean M) ^ 2).toNNReal := by
    rw [gaussianReal_map_mul_const, mul_zero, div_eq_mul_inv, mul_comm v, ← inv_pow,
      Real.toNNReal_mul (sq_nonneg _)]
    congr 2
    exact Subtype.ext (Real.coe_toNNReal _ (sq_nonneg _)).symm
  simp only [g.posteriorMark_integral M hf hb, sub_zero, id_eq] at h
  simp only [markedPosterior_sub, div_eq_mul_inv, ← mul_assoc]
  refine ⟨h.forall_aemeasurable, aemeasurable_id, ?_⟩
  simpa only [Measure.map_id, hs, div_eq_mul_inv] using h.tendsto

end AdaptiveRule
end ParticleReview
