module

public import ParticleG3Limit
public import ParticleG3Uniform
public import ParticleG3Gaussian

/-! # G3. A positive semidefinite fit for cuts and completed marked totals

The estimate uses only the observed families, marks and event indices.
The suprema and finite maximum are taken before the squared error is averaged.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M)
    {H C D : ℝ} {f g : Point d → ℝ}

theorem g3Covariance_pair (hrev : S.Reversible) (hH : 0 ≤ H) (i j : G3Kind)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    UniformPairL2 M H (fun n ω t u => g3Gram (g3Score S i f) (g3Score S j g) n ω t u -
      g3Target S i f j g t u) := by
  obtain ⟨_,hx⟩ := g3Observed_score S hH i hf bf
  obtain ⟨_,hy⟩ := g3Observed_score S hH j hg bg
  exact g3Gram_uniform S hH hx hy (g3PairLLN S hrev hH i j hf hg bf bg)

def JointGenealogicalCovariance (H : ℝ) (I : Fin p → G3Kind) (F : Fin p → Point d → ℝ) : Prop :=
  (∀ T n ω, (g3Covariance S I F T n ω).PosSemidef) ∧
  UniformPairL2 M H (fun n ω t u => ⨆ ij : Fin p × Fin p,
    |g3Gram (g3Score S (I ij.1) (F ij.1)) (g3Score S (I ij.2) (F ij.2)) n ω t u -
      g3Target S (I ij.1) (F ij.1) (I ij.2) (F ij.2) t u|)

/-- G3 on the original rows. Times can differ, entries can repeat, and
the limiting covariance need not be invertible. -/
theorem jointGenealogicalCovariance (hrev : S.Reversible) (hH : 0 ≤ H)
    (I : Fin p → G3Kind) (F : Fin p → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (bf : ∀ i, ∃ C : ℝ, ∀ x, |F i x| ≤ C) :
    JointGenealogicalCovariance S H I F := by
  refine ⟨g3Covariance_posSemidef S I F,?_⟩
  exact UniformPairL2.finite_max (X := fun ij : Fin p × Fin p =>
    fun n ω t u => g3Gram (g3Score S (I ij.1) (F ij.1)) (g3Score S (I ij.2) (F ij.2)) n ω t u -
      g3Target S (I ij.1) (F ij.1) (I ij.2) (F ij.2) t u)
    (fun ij => g3Covariance_pair S hrev hH _ _ (hf ij.1) (hf ij.2)
      (bf ij.1).choose_spec (bf ij.2).choose_spec)

/-- The original Gaussian proposal and the two-time G5.61 covariance,
for any finite list of bounded Borel marks. -/
theorem markedGenealogicalCovariance (M : Model d) (hH : 0 ≤ H)
    (F : Fin p → Point d → ℝ) (hf : ∀ i, EvidenceBounds.BB (F i)) :
    UniformPairL2 M H (fun n ω t u => ⨆ ij : Fin p × Fin p,
      |(∑ a, totalScore (.gaussian M) n (completed n t) a ω (F ij.1) *
        totalScore (.gaussian M) n (completed n u) a ω (F ij.2)) / population n -
        markedLimitCov M t (F ij.1) u (F ij.2)|) := by
  let R := RefreshSchedule.gaussian M
  let X (ij : Fin p × Fin p) n ω t u :=
    g3Gram (g3Score R .total (F ij.1)) (g3Score R .total (F ij.2)) n ω t u -
      markedLimitCov M t (F ij.1) u (F ij.2)
  apply UniformPairL2.finite_max (X := X)
  intro ij
  let Y n ω t u := g3Gram (g3Score R .total (F ij.1)) (g3Score R .total (F ij.2)) n ω t u -
    g3Target R .total (F ij.1) .total (F ij.2) t u
  have hy : UniformPairL2 M H Y :=
    g3Covariance_pair R (RefreshSchedule.gaussian_reversible M) hH .total .total
      (hf ij.1).meas (hf ij.2).meas (hf ij.1).bound.choose_spec (hf ij.2).bound.choose_spec
  have he n ω (z : ClockInterval H × ClockInterval H) :
      |X ij n ω z.1 z.2| = |Y n ω z.1 z.2| := by
    unfold X Y
    rw [← g3Gaussian_target M z.1.2.1 z.2.2.1 (hf ij.1) (hf ij.2)]
    rfl
  have hs (n) : pairSup H (X ij n) = pairSup H (Y n) :=
    funext fun ω => iSup_congr (he n ω)
  refine ⟨fun n ω => ?_,fun n => by rw [hs]; exact hy.2.1 n,
    fun n => by rw [hs]; exact hy.2.2.1 n,?_⟩
  · simp_rw [he]
    exact hy.1 n ω
  · simp_rw [hs]
    exact hy.2.2.2

end ParticleReview
