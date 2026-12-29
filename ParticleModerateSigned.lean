module

public import ParticleModerateSignedPair
public import ParticleModerateSignedBound

/-! # Fitted signed covariance convergence at diverging observation times

The two observation indices may diverge at different rates. They may
depend on the entire observed row and need no deterministic upper bound. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling NestedSampling.EvidenceBounds
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {f g : Point d → ℝ} {J K : EventRule M} {p : ℕ}

theorem gaussian_late_cov_pair_lp (hf : BB f) (hg : BB g)
    (hj : ∀ n, Measurable (J n)) (hk : ∀ n, Measurable (K n))
    (hJ : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ J n ω)
    (hK : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ K n ω) (hp : 0 < p) :
    let Q := lateMarkVariance (.gaussian M)
    FitLp M (fun n ω => lateCov (.gaussian M) f g n ω (J n ω) (K n ω))
      ((Q (fun x => f x + g x) - Q f - Q g) / 2) p :=
  g3_cross_lp hf hg (gaussian_late_cov_pair_consistent M hf hg hj hk hJ hK) hp

theorem gaussian_late_cov_lp (hf : BB f) (hg : BB g) (hm : ∀ n, Measurable (J n))
    (hl : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ J n ω) (hp : 0 < p) :
    let Q := lateMarkVariance (.gaussian M)
    FitLp M (fun n ω => lateCov (.gaussian M) f g n ω (J n ω) (J n ω))
      ((Q (fun x => f x + g x) - Q f - Q g) / 2) p :=
  gaussian_late_cov_pair_lp M hf hg hm hm hl hl hp

end ParticleReview.Shrinking
