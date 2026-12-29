module

public import ParticleLateLaw
public import ParticleShrinkingPosterior

/-! # Influence mark of a completed posterior ratio

The denominator on each stream is strictly positive. The normalized
contrast therefore represents its error exactly up to the estimated evidence
divided by the true evidence.
The mark can be any bounded Borel observable, including a signed contrast.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {f : Point d → ℝ} {B : ℝ}

def posteriorInfluence (f : Point d → ℝ) (x : Point d) : ℝ :=
  M.likelihood x * (f x - posteriorMean M f) / M.evidence

theorem posteriorInfluence_bb (hf : Measurable f) (bf : ∀ x, |f x| ≤ B) :
    EvidenceBounds.BB (posteriorInfluence M f) := by
  have h : EvidenceBounds.BB f := ⟨hf,B,bf⟩
  unfold posteriorInfluence
  simp only [div_eq_mul_inv]
  exact ((EvidenceBounds.likelihood M).mul (h.sub (.const _))).mul (.const _)

theorem posteriorInfluence_integral (hf : Measurable f) (bf : ∀ x, |f x| ≤ B) :
    ∫ x, posteriorInfluence M f x ∂M.prior = 0 := by
  have hZ : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hL := EvidenceBounds.likelihood M
  have hg := hL.mul (show EvidenceBounds.BB f from ⟨hf,B,bf⟩)
  have hi {g : Point d → ℝ} (h : EvidenceBounds.BB g) : Integrable g M.prior :=
    Integrable.of_bound h.meas.aestronglyMeasurable h.bound.choose (ae_of_all _ h.bound.choose_spec)
  simp only [posteriorInfluence,mul_sub]
  rw [integral_div,integral_sub (hi hg) ((hi hL).mul_const _),integral_mul_const]
  change ((_ - M.evidence * posteriorMean M f) / M.evidence) = 0
  rw [posteriorMean,mul_div_cancel₀ _ hZ.ne',sub_self,zero_div]

theorem gridTotal_linear_pair (S : RefreshSchedule M) (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) (g h : Point d → ℝ) (a b : ℝ) :
    gridTotal S (fun x => a * g x + b * h x) n ω k =
      a * gridTotal S g n ω k + b * gridTotal S h n ω k := by
  have hd (w : ℝ) (x : Point d) : w * (a * g x + b * h x) = a * (w * g x) + b * (w * h x) := by
    ring
  simp only [gridTotal,RefreshSchedule.liveMean,hd,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem posteriorInfluence_total (f : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    gridTotal (.gaussian M) (posteriorInfluence M f) n ω k =
      (gridPosterior (.gaussian M) f n ω k - posteriorMean M f) *
        (gridTotal (.gaussian M) M.likelihood n ω k / M.evidence) := by
  have he : posteriorInfluence M f = fun x => M.evidence⁻¹ * (M.likelihood x * f x) +
      (-posteriorMean M f / M.evidence) * M.likelihood x := by
    funext x
    unfold posteriorInfluence
    ring
  rw [he,gridTotal_linear_pair,gridPosterior]
  have hz := (gridTotal_likelihood_pos (.gaussian M) n ω k).ne'
  field_simp
  ring

end ParticleReview.Shrinking
