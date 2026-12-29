module

public import ParticleAdaptiveRawRule

/-! # Target A. Agreement up to the first clipping event

Compare schedules on just the second algorithm's cloud. Shared primitive
noise includes initialization, the fresh deletion order, the survivor
label, the proposal increments and acceptance uniforms. The conclusion
includes birth K+1 because G2T.7 can use a fractional final birth. -/

@[expose] public section
noncomputable section
open NestedSampling
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview
variable {d : ℕ}

theorem AdaptiveRule.agreement_of_select {M : Model d} (A B : AdaptiveRule M)
    {n K : ℕ} (ω : Noise M.toSamplerData n)
    (h : ∀ k ≤ K, A.select n k (B.live n ω k) (ω.2 k).1 =
      B.select n k (B.live n ω k) (ω.2 k).1) :
    (∀ j ≤ K+1, A.live n ω j = B.live n ω j) ∧
      (∀ j ≤ K+1, A.birth n ω j = B.birth n ω j) := by
  have he (k : ℕ) (hk : k ≤ K) :
      A.eventBirth k (B.live n ω k) (ω.2 k) = B.eventBirth k (B.live n ω k) (ω.2 k) := by
    unfold eventBirth
    rw [h k hk]
  have hl (j : ℕ) (hj : j ≤ K+1) : A.live n ω j = B.live n ω j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [live,live,ih (by omega),he j (by omega)]
  refine ⟨hl,fun j hj => ?_⟩
  unfold birth
  rw [hl (j-1) (by omega),he (j-1) (by omega)]

/-- Before clipping changes a matrix the fitted covariance is already
positive definite. Thus both rules use the same Gaussian square root
even on paths with ties or repeated positions. -/
theorem rawRule_agreement (M : Model d) {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (κ : ℝ) {n K : ℕ} (ω : Noise M.toSamplerData n)
    (h : ∀ k ≤ K,
      let X := (clippedRule M c C κ).live n ω k
      let o := (ω.2 k).1
      clippedMatrix M c C κ k X o = κ • empiricalCov (X ∘ (victim M.toSamplerData X o).succAbove)) :
    (∀ j ≤ K+1, (rawRule M κ).live n ω j = (clippedRule M c C κ).live n ω j) ∧
      (∀ j ≤ K+1, (rawRule M κ).birth n ω j = (clippedRule M c C κ).birth n ω j) := by
  apply AdaptiveRule.agreement_of_select
  intro k hk
  have hp := clippedMatrix_posDef M c C κ hc hcC k ((clippedRule M c C κ).live n ω k)
    (ω.2 k).1
  rw [h k hk] at hp
  rw [rawRule_select,clippedRule_select,rawMatrix,rawFit_eq_of_posDef hp,h k hk]

end ParticleReview
