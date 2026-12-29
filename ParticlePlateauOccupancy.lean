module

public import ParticlePlateauOccupancyFluid
public import ParticlePlateauSequenceLaw
public import ParticleOccupancy

/-! # Fixed-horizon depletion and loss of a finite state

A state remains in the fluid cloud exactly while its left endpoint is
below the strict cutoff. In this regime M1 controls all completed indices
simultaneously. The labelled sequence law transfers the result to any
implementation of the same attempted kernels. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Plateau.Weights
variable {m d : ℕ} {M : Model d} {S : RefreshSchedule M}
  (w : Weights m) (P : RankPresentation S (Fin m × U)) (T : Fin M.T → w.Transition)

private def depleted (i : Fin m) (H b : ℝ) (n : ℕ) :
    Set (RankPresentation.Sequence (Fin m × U) n) :=
  {x | ∃ k ≤ completed n H, (∑ j, stateTest i ((x k).1 j)) / population n ≤ b}

private theorem measurableSet_depleted (i : Fin m) (H b : ℝ) (n : ℕ) :
    MeasurableSet (depleted i H b n) := by
  simp only [depleted, ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  by_cases hk : k ≤ completed n H
  · simp only [hk, true_and]
    exact measurableSet_le ((Finset.measurable_fun_sum _ fun j _ =>
      (measurable_stateTest i).comp ((measurable_pi_apply j).comp
        (measurable_pi_apply k).fst)).div_const _) measurable_const
  · simp [hk]

private theorem stateTest_encode (i : Fin m) :
    stateTest i ∘ P.encode = {x | (P.encode x).1 = i}.indicator (fun _ => 1) := by
  funext x
  simp [stateTest, Set.indicator]

/-- For b below the uniform fluid lower bound, the probability of a live
fraction at most b at any completed index through floor(NH) is at most
Cₚ N^(-p/2). Each labelled copy contributes separately. -/
theorem state_depletion_bound
    (h : P.Realizes w.prior w.comparison (fun i => (T i).kernel))
    (i : Fin m) {H b : ℝ} (hH : 0 ≤ H)
    (hb : b < min (w.p i) ((r H - w.left i) / r H)) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (P.targetLaw n).real {ζ | ∃ k ≤ completed n H, P.targetLiveMean n ζ k (stateTest i) ≤ b} ≤
        C / Real.sqrt (population n)^p := by
  obtain ⟨S', Q, he, hQ, hrev, _⟩ := w.exists_presentation M T
  let A := {x | (Q.encode x).1 = i}
  have hA : MeasurableSet A := measurableSet_eq_fun Q.measurable_encode.fst measurable_const
  let c := min (w.p i) ((r H - w.left i) / r H)
  have hc (s : ℝ) (hs : s ∈ Icc 0 H) : c ≤ fluidLiveMean M s (A.indicator (fun _ => 1)) := by
    have hlow := w.state_fluid_lower Q (w.mass_eq_rank he) i hs
    rw [targetFluidMean_eq Q s (measurable_stateTest i), stateTest_encode] at hlow
    exact hlow
  obtain ⟨C,hC,hbound⟩ := occupancy_depletion_bound S' hrev hH hA hb hc p hp
  refine ⟨C,hC,fun n => ?_⟩
  have hD := measurableSet_depleted i H b n
  change (P.targetLaw n).real (P.targetSequence n ⁻¹' depleted i H b n) ≤ _
  rw [Measure.real, ← Measure.map_apply (P.measurable_targetSequence n) hD,
    P.targetSequence_law_of_realizes Q h hQ, Measure.map_apply (Q.measurable_targetSequence n) hD,
    ← (Q.measurePreserving_inputs n).map_eq, Measure.map_apply
      (Q.measurePreserving_inputs n).measurable (hD.preimage (Q.measurable_targetSequence n))]
  change (runLaw M.toSamplerData n).real {ω | ∃ k ≤ completed n H,
    Q.targetLiveMean n (Q.inputs n ω) k (stateTest i) ≤ b} ≤ _
  simpa only [Q.targetLiveMean_inputs, stateTest_encode] using hbound n

/-- A fixed state with positive fluid occupancy at H is present at every
completed index through floor(NH), outside an event of order N^(-p/2).
Neither irreducibility nor a refresh between different states is required. -/
theorem state_empty_bound
    (h : P.Realizes w.prior w.comparison (fun i => (T i).kernel))
    (i : Fin m) {H : ℝ} (hH : 0 ≤ H) (hi : w.left i < r H) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (P.targetLaw n).real {ζ | ∃ k ≤ completed n H, ∀ j, (P.targetLive n ζ k j).1 ≠ i} ≤
        C / Real.sqrt (population n)^p := by
  have hpos : 0 < min (w.p i) ((r H - w.left i) / r H) :=
    lt_min (w.pos i) (div_pos (sub_pos.mpr hi) (Real.exp_pos _))
  obtain ⟨C,hC,hbound⟩ := w.state_depletion_bound P T h i hH hpos p hp
  refine ⟨C,hC,fun n => le_trans (measureReal_mono ?_) (hbound n)⟩
  rintro ζ ⟨k,hk,hzero⟩
  exact ⟨k,hk,by simp [RankPresentation.targetLiveMean, stateTest, Set.indicator, hzero]⟩

end ParticleReview.Plateau.Weights
