module

public import ParticleAdaptiveRawPositive
public import ParticleAdaptiveRawBand
public import ParticleAdaptiveRawFitLimit
public import ParticleAdaptiveRawCoupling
public import ParticleAdaptiveRawObservations

/-! # Target A. Clipping is inactive with probability tending to one

Inspect all pre-birth covariances on the clipped row, including the one
for the possible fractional birth. Outside this single event both rows
give identical observations for every mark and every time on the horizon. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview
variable {d n : ℕ} {c C κ H : ℝ}

/-- The band is chosen before the population size, time or test. -/
theorem rawBand_exists (M : Model d) (hκ : 0 < κ) (H : ℝ) :
    ∃ c C : ℝ, RawBand M κ H c C :=
  rawBand_of_posDef M hκ fun _ hs => oracleCov_posDef M hs.1

/-- Activation means a change of matrix, measured before the fallback.
The cloud and the deletion order are those of the clipped run. -/
def clipActivation (M : Model d) (c C κ H : ℝ) (n : ℕ) : Set (Noise M.toSamplerData n) :=
  {ω | ∃ k ≤ completed n H,
    let X := (clippedRule M c C κ).live n ω k
    let o := (ω.2 k).1
    clippedMatrix M c C κ k X o ≠ κ • empiricalCov (X ∘ (victim M.toSamplerData X o).succAbove)}

theorem measurableSet_clipActivation (M : Model d) (c C κ H : ℝ) (n : ℕ) :
    MeasurableSet (clipActivation M c C κ H n) := by
  let S := clippedRule M c C κ
  simp only [clipActivation,ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  by_cases hk : k ≤ completed n H
  · simp only [hk,true_and]
    exact (measurableSet_eq_fun (S.measurable_clippedMatrix c C κ n k)
      ((S.measurable_rawCov n k).const_smul κ)).compl
  · simp [hk]

namespace RawBand
variable {M : Model d} (h : RawBand M κ H c C)
include h

/-- A uniform perturbation of the unscaled empirical covariance suffices.
No rate for this estimate is assumed. -/
theorem activation_tendsto (hH : 0 ≤ H) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real (clipActivation M c C κ H n))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (rawCov_uniform M h.pos h.lt.le κ hH h.stable.choose_spec.1)
    (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_)
  rintro ω ⟨k,hk,hne⟩
  refine ⟨k,hk,lt_of_not_ge fun ha => hne ?_⟩
  exact h.fit_eq (AdaptiveRule.survivor_grid_mem hH hk) (empiricalCov_posSemidef _).isHermitian ha

theorem agreement {ω : Noise M.toSamplerData n} (ha : ω ∉ clipActivation M c C κ H n) :
    (rawRule M κ).PrefixAgreement (clippedRule M c C κ) ω (completed n H) := by
  obtain ⟨hl,hb⟩ := rawRule_agreement M h.pos h.lt.le κ (K := completed n H) ω
    (fun k hk => not_ne_iff.mp fun hne => ha ⟨k,hk,hne⟩)
  exact ⟨hl,hb⟩

/-- Until activation the raw row itself has nonsingular fits throughout. -/
theorem raw_posDef {ω : Noise M.toSamplerData n} (ha : ω ∉ clipActivation M c C κ H n)
    {k : ℕ} (hk : k ≤ completed n H) :
    let X := (rawRule M κ).live n ω k
    (κ • empiricalCov (X ∘ (victim M.toSamplerData X (ω.2 k).1).succAbove)).PosDef := by
  intro X
  unfold X
  rw [(h.agreement ha).live _ (Nat.le_succ_of_le hk)]
  have he := clippedMatrix_posDef M c C κ h.pos h.lt.le k
    ((clippedRule M c C κ).live n ω k) (ω.2 k).1
  exact (not_ne_iff.mp (fun hne => ha ⟨k,hk,hne⟩)) ▸ he

end RawBand
end ParticleReview
