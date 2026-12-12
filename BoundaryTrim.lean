module

public import RecordTies
public import CutoffDynamics

/-! # The physical site at the historical trimming boundary -/

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace NestedSampling
variable {d : ℕ}

/-- When mass identifies each historical site uniquely, all live labels at the cutoff
occupy the next deletion site. Their total live weight is one minus the strict trim. -/
theorem liveMean_eq_strictTrim_add_site_of_injOn (M : Model d) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) (hinj : InjOn M.mass (recordedSites M.toSamplerData n ω k))
    (f : Point d → ℝ) :
    liveMean M.toSamplerData n ω k f =
      recordMean M n ω k (cutTest M (currentMass M n ω k) f) +
      (1 - recordMean M n ω k (cutTest M (currentMass M n ω k) (fun _ => 1))) *
        f (deleted M.toSamplerData n ω (k+1)) := by
  let D := M.toSamplerData
  let X := live D n ω k
  let q := currentMass M n ω k
  let z := deleted D n ω (k+1)
  have hz : z ∈ recordedSites D n ω k :=
    live_mem_recordedSites D n ω k (victim D X (ω.2 k).1)
  have hq : M.mass z = q := ProofPlan.revealedMass_succ M M.likelihood_lt_iff_mass_lt n ω k
  let weight (x : Point d) : ℝ := if M.mass x = q then 1 else 0
  have hsite (i : Label n) :
      (if M.mass (X i) = q then f (X i) else 0) = weight (X i) * f z := by
    by_cases hi : M.mass (X i) = q
    · have hx := hinj (live_mem_recordedSites D n ω k i) hz (hi.trans hq.symm)
      simpa [weight, hi] using congrArg f hx
    · simp [weight, hi]
  have hbound : liveMean D n ω k (fun x => if M.mass x = q then f x else 0) =
      liveMean D n ω k weight * f z := by
    change (∑ i, if M.mass (X i) = q then f (X i) else 0) / (n + 2 : ℝ) =
      ((∑ i, weight (X i)) / (n + 2 : ℝ)) * f z
    simp only [hsite, ← Finset.sum_mul]
    ring
  have hone : liveMean D n ω k (fun _ => 1) = 1 := by
    simp [liveMean, show (n + 2 : ℝ) ≠ 0 by positivity]
  have hw : liveMean D n ω k weight = 1 - recordMean M n ω k (cutTest M q (fun _ => 1)) := by
    have h := liveMean_eq_recordMean_cut_add_boundary M n ω k (fun _ => 1)
    change liveMean D n ω k (fun _ => 1) = recordMean M n ω k (cutTest M q (fun _ => 1)) +
      liveMean D n ω k weight at h
    linarith
  rw [liveMean_eq_recordMean_cut_add_boundary, hbound, hw]

/-- One full row event suffices for every event index and every real-valued test. -/
theorem ae_liveMean_eq_strictTrim_add_site (M : Model d) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ k (f : Point d → ℝ),
      liveMean M.toSamplerData n ω k f =
        recordMean M n ω k (cutTest M (currentMass M n ω k) f) +
        (1 - recordMean M n ω k (cutTest M (currentMass M n ω k) (fun _ => 1))) *
          f (deleted M.toSamplerData n ω (k+1)) :=
  (ae_injOn_mass_recordedSites M n).mono fun ω hω k f =>
    liveMean_eq_strictTrim_add_site_of_injOn M n ω k (hω k) f

/-- Removing the victim subtracts precisely its test value from the labelled sum, including
when other labels at its site survive and contribute to the birth prediction. -/
theorem survivorBirthMean_eq_liveMean_sub_deleted (D : SamplerData d) (n : ℕ)
    (ω : Noise D n) (k : ℕ) (f : Point d → ℝ) :
    let z := deleted D n ω (k+1)
    let g := walkTest D (D.likelihood z) f
    survivorBirthMean D (live D n ω k) (ω.2 k).1 f =
      (population n * liveMean D n ω k g - g z) / (n + 1 : ℝ) := by
  let X := live D n ω k
  let i := victim D X (ω.2 k).1
  let g := walkTest D (D.likelihood (X i)) f
  change (∑ a, g (X (i.succAbove a))) / (n + 1 : ℝ) =
    ((n + 2 : ℝ) * ((∑ j, g (X j)) / (n + 2 : ℝ)) - g (X i)) / (n + 1 : ℝ)
  rw [mul_div_cancel₀ _ (by positivity), Fin.sum_univ_succAbove (fun j => g (X j)) i, add_sub_cancel_left]

/-- In the survivor prediction the strict historical records retain their full weight.
Exactly one live label is removed from the weight of the boundary site. -/
theorem ae_survivorBirthMean_eq_strictTrim (M : Model d) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ k (f : Point d → ℝ),
      let D := M.toSamplerData
      let z := deleted D n ω (k+1)
      let q := currentMass M n ω k
      let g := walkTest D (D.likelihood z) f
      (n + 1 : ℝ) * survivorBirthMean D (live D n ω k) (ω.2 k).1 f =
        population n * recordMean M n ω k (cutTest M q g) +
        (population n * (1 - recordMean M n ω k (cutTest M q (fun _ => 1))) - 1) * g z := by
  filter_upwards [ae_liveMean_eq_strictTrim_add_site M n] with ω hω
  intro k f
  dsimp only
  rw [survivorBirthMean_eq_liveMean_sub_deleted, mul_div_cancel₀ _ (by positivity), hω k]
  ring

end NestedSampling
