module

public import ParticleFamilyLimit
public import ParticleFamilyPlugin

/-! # G1. Single-run covariance from the seed forest

Every replacement inherits the pre-event family of its seed, irrespective
of whether the new position equals that seed. Both versions below take the
supremum over the entire time square before integrating on each physical row.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview
variable {d m : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

/-- G1 for one pair of arbitrary bounded Borel marks. The fitted version
uses the two observed live means and the correction 1 + min t u. -/
theorem genealogicalCovariance_pair (hrev : S.Reversible) (hH : 0 ≤ H)
    {f g : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    UniformPairL2 M H (fun n ω t u => markedGram S n ω t f u g - markedGramTarget S t f u g) ∧
    UniformPairL2 M H (fun n ω t u => familyCovarianceFit S n ω t f u g - cutCovariance S t f u g) :=
  ⟨markedGram_uniform S (markedGramLLN S hrev) hH hf hg bf bg,
    familyCovarianceFit_uniform S hrev (markedGramLLN S hrev) hH hf hg bf bg⟩

/-- G1. The maximum over pairs of marks is inside the squared supremum,
including a zero maximum when the list is empty. -/
theorem genealogicalCovariance (hrev : S.Reversible) (hH : 0 ≤ H)
    (F : Fin m → Point d → ℝ) (hf : ∀ i, Measurable (F i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |F i x| ≤ B) :
    GenealogicalCovariance S H F :=
  genealogicalCovariance_of_markedGramLLN S hrev (markedGramLLN S hrev) hH F hf bf

end ParticleReview
