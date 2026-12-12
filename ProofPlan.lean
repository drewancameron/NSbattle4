module

public import Challenge

/-!
# Interfaces for the joint CLT proof plan

Run `lake env lean ProofPlan.lean` to check this file against the challenge.
The event lemmas check the indexing used in the plan. The assembly lemma
tracks which conclusions must use the same probability law.
-/

@[expose] public section

noncomputable section
open MeasureTheory

namespace NestedSampling.ProofPlan

variable {d m l : ℕ}

/-- Every fresh ordering selects a label of minimum likelihood, including on ties. -/
theorem victim_min (D : SamplerData d) {n : ℕ} (X : Label n → Point d)
    (o : OrderCode n) (i : Label n) :
    D.likelihood (X (victim D X o)) ≤ D.likelihood (X i) := by
  classical
  let σ := decodeOrder n o
  let f := fun j => D.likelihood (X (σ j))
  let a := Finset.univ.inf' Finset.univ_nonempty f
  let ties := Finset.univ.filter (fun j => f j = a)
  have ht : ties.Nonempty := by
    obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, he.symm⟩⟩
  change f (ties.min' ht) ≤ D.likelihood (X i)
  rw [(Finset.mem_filter.mp (ties.min'_mem ht)).2]
  exact (Finset.inf'_le f (Finset.mem_univ (σ.symm i))).trans_eq (by simp [f])

/-- Event k+1 reveals the maximum of the population after event k. -/
theorem revealedMass_succ (M : Model d)
    (reverseOrder : ∀ x y, M.likelihood x < M.likelihood y ↔ M.mass y < M.mass x)
    (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    revealedMass M n ω (k+1) = currentMass M n ω k := by
  let X := live M.toSamplerData n ω k
  let o := (ω.2 k).1
  let i := victim M.toSamplerData X o
  change M.mass (X i) = Finset.univ.sup' Finset.univ_nonempty (fun j => M.mass (X j))
  apply le_antisymm (Finset.le_sup' (fun j => M.mass (X j)) (Finset.mem_univ i))
  apply Finset.sup'_le
  intro j _
  exact le_of_not_gt fun h => (not_lt_of_ge (victim_min M.toSamplerData X o j))
    ((reverseOrder (X j) (X i)).mpr h)

/-- History through the deletion order for event k+1. -/
abbrev DeletionHistory (D : SamplerData d) (n k : ℕ) :=
  (Label n → Point d) × (Fin k → EventNoise D n) × OrderCode n

def deletionHistory (D : SamplerData d) (n k : ℕ) (ω : Noise D n) : DeletionHistory D n k :=
  (ω.1, fun j => ω.2 j.val, (ω.2 k).1)

/-- One-birth proof obligation. P takes the deleted position, test and seed.
Testing against the deletion history gives an integral form of the conditional law. -/
def OneBirthLaw (D : SamplerData d) (P : Point d → (Point d → ℝ) → Point d → ℝ) : Prop :=
  ∀ (n k : ℕ) (f : Point d → ℝ), Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    let past := deletionHistory D n k
    let payoff := fun ω => f (birth D n ω (k+1))
    let prediction := fun ω =>
      let X := live D n ω k
      let i := victim D X (ω.2 k).1
      (∑ a : Fin (n+1), P (X i) f (X (i.succAbove a))) / (n+1 : ℝ)
    Measurable[MeasurableSpace.comap past inferInstance] prediction ∧
    Integrable payoff (runLaw D n) ∧ Integrable prediction (runLaw D n) ∧
    ∀ g : DeletionHistory D n k → ℝ, Measurable g → (∃ C : ℝ, ∀ h, |g h| ≤ C) →
      (∫ ω, g (past ω) * payoff ω ∂runLaw D n) =
        ∫ ω, g (past ω) * prediction ω ∂runLaw D n

/-- Stage 1 averages the very same finite fold as eventBirth, from a specified seed. -/
abbrev BorelBirthLaw (D : SamplerData d) : Prop :=
  OneBirthLaw D fun y f x =>
    ∫ steps : Fin D.T → Point d × ℝ,
      f ((List.finRange D.T).foldl (fun z j => attempt D (D.likelihood y) z (steps j)) x)
      ∂(Measure.pi fun _ : Fin D.T => D.proposal.prod unitDraw)

/-- Stage 2 identifies the physical kernel in the conditional law with the mass kernel. -/
abbrev MassBirthLaw (M : Model d) : Prop :=
  OneBirthLaw M.toSamplerData fun y => replacementTest M (M.mass y)

/-- Supply the indicated proofs for a single joint law to obtain the exact challenge type. -/
theorem assemble (M : Model d) (F : Tests M m l) (H : ℝ) (hH : 0 ≤ H)
    (positive : PositiveCutoffs M) (mass : massRegular M)
    (response : backwardRegular M H) (covariance : covarianceRegular M F H)
    (ν : ProbabilityMeasure (LimitPaths H (Coord m l)))
    (gaussian : GaussianPathLaw M F H ν)
    (raw : J1Weak H (runLaw M.toSamplerData) ν.toMeasure (fluctuation M F) pathValue)
    (poly : UniformWeak H (runLaw M.toSamplerData) ν.toMeasure
      (fun n ω => polygon H (n+2) (fluctuation M F n ω)) pathValue)
    (rawMoments : PathMoments M F H (fluctuation M F) ν)
    (polyMoments : PathMoments M F H (fun n ω => polygon H (n+2) (fluctuation M F n ω)) ν)
    (parts : J1Weak H (runLaw M.toSamplerData) ν.toMeasure (withEvidence M F)
      (withEvidenceLimit M F))
    (observations : ObservationMoments M F H) (companions : CompanionEstimates M F H)
    (stopped : StoppedEvidenceCLT M F H) :
    JointCLTConclusion M F H :=
  ⟨positive, mass, response, covariance,
    ⟨ν, gaussian, raw, poly, rawMoments, polyMoments, parts⟩, observations, companions, stopped⟩

end NestedSampling.ProofPlan
