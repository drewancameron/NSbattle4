module

public import ParticleOccupancyPrefix
public import ParticleOccupancyBlock

/-! # Continuing avoidance after an arbitrary prefix event

Let `E` be measurable for the deletion history at step `j`, and suppose
every live label through `j` lies outside the target on `E`. Each later
birth enters the target with conditional probability at most a constant
multiple of its prior mass, by `occupancy_birth_upper` applied to `E`
intersected with avoidance so far. Iterating over deterministic indices
gives the factor `(1 - C * prior A) ^ (u - j)`. The prefix event may be
rare. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

/-- Avoidance of `A` by every live label through index `k`, from
initialization. -/
def occupancyMissed (M : Model d) (A : Set (Point d)) (n k : ℕ) :
    Set (Noise M.toSamplerData n) :=
  {ω | ∀ l ≤ k, ∀ i, live M.toSamplerData n ω l i ∉ A}

theorem deletionSigma_mono_index (M : Model d) (n : ℕ) {l k : ℕ} (hl : l ≤ k) :
    deletionSigma M.toSamplerData n l ≤ deletionSigma M.toSamplerData n k := by
  rcases hl.eq_or_lt with he|he
  · exact he ▸ le_rfl
  exact (deletionSigma_le_completed_succ M.toSamplerData n l).trans
    (((completedFiltration M.toSamplerData n).mono he).trans
      (completed_le_deletionSigma M.toSamplerData n k))

theorem measurable_occupancyMissed (M : Model d) {A : Set (Point d)}
    (hA : MeasurableSet A) (n k : ℕ) :
    MeasurableSet[deletionSigma M.toSamplerData n k] (occupancyMissed M A n k) := by
  let D := M.toSamplerData
  let : MeasurableSpace (Noise D n) := deletionSigma D n k
  change MeasurableSet {ω : Noise D n | ∀ l ≤ k, ∀ i, live D n ω l i ∉ A}
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun l => MeasurableSet.iInter fun hl =>
    MeasurableSet.iInter fun i => ?_
  exact ((measurable_live_deletionHistory D n l).mono
    (deletionSigma_mono_index M n hl) le_rfl).eval hA.compl

theorem occupancyMissed_succ (M : Model d) {A : Set (Point d)} {n k : ℕ}
    {ω : Noise M.toSamplerData n} (h : ω ∈ occupancyMissed M A n k)
    (hb : birth M.toSamplerData n ω (k+1) ∉ A) : ω ∈ occupancyMissed M A n (k+1) := by
  intro l hl i
  rcases hl.eq_or_lt with he|he
  · subst l
    rw [live,Function.update_apply]
    split
    · exact hb
    exact h k le_rfl _
  exact h l (Nat.le_of_lt_succ he) i

/-- Survival after a successful prefix event. On an event `E` in the
deletion history at `j` on which the cloud has missed `A` so far, the
probability of `E` together with avoidance through `u` is at least
`(1 - C * prior A) ^ (u - j)` times the probability of `E`. -/
theorem occupancy_continue (M : Model d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n j u : ℕ} {A : Set (Point d)} {E : Set (Noise M.toSamplerData n)},
      j ≤ u → MeasurableSet A → (∀ x ∈ A, M.mass x < r 1) →
      0 ≤ 1 - C * M.prior.real A →
      MeasurableSet[deletionSigma M.toSamplerData n j] E →
      (∀ ω ∈ E, ∀ l ≤ j, ∀ i, live M.toSamplerData n ω l i ∉ A) →
      (1 - C * M.prior.real A)^(u-j) * (runLaw M.toSamplerData n).real E ≤
        (runLaw M.toSamplerData n).real
          {ω | ω ∈ E ∧ ∀ l ≤ u, ∀ i, live M.toSamplerData n ω l i ∉ A} := by
  obtain ⟨C,hC,hupper⟩ := occupancy_birth_upper M
  refine ⟨C,hC,?_⟩
  intro n j u A E hju hA ha hs hE hmiss
  let μ := runLaw M.toSamplerData n
  let G := fun k => E ∩ occupancyMissed M A n k
  let F := fun k => {ω : Noise M.toSamplerData n | birth M.toSamplerData n ω (k+1) ∈ A}
  let x := fun k => μ.real (G k)
  have hstep (k : ℕ) (hk : j ≤ k) : (1 - C * M.prior.real A) * x k ≤ x (k+1) := by
    have hg : MeasurableSet[deletionSigma M.toSamplerData n k] (G k) :=
      (deletionSigma_mono_index M n hk _ hE).inter (measurable_occupancyMissed M hA n k)
    have hu := hupper n k hA ha hg (fun _ h => h.2 k le_rfl)
    have hf : MeasurableSet (F k) := measurable_birth M.toSamplerData n _ hA
    change μ.real (G k ∩ F k) ≤ C * M.prior.real A * μ.real (G k) at hu
    have hsub : μ.real (G k \ F k) ≤ μ.real (G (k+1)) :=
      measureReal_mono fun _ h => ⟨h.1.1,occupancyMissed_succ M h.1.2 h.2⟩
    change (1 - C * M.prior.real A) * μ.real (G k) ≤ μ.real (G (k+1))
    linarith only [hu,hsub,measureReal_inter_add_sdiff (μ := μ) (s := G k) hf]
  have hsurv := occupancy_survival (1 - C * M.prior.real A) hs x j hstep (u-j)
  have hj : G j = E := Set.inter_eq_left.mpr fun ω h => hmiss ω h
  rw [Nat.add_sub_cancel' hju] at hsurv
  change _ * μ.real (G j) ≤ μ.real (G u) at hsurv
  rw [hj] at hsurv
  exact hsurv

end ParticleReview.Shrinking
