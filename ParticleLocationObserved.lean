module

public import ParticleLocationSequence
public import ParticleLocationBoth

/-! # Observing the first birth in the direct disc history

The initial record contains the cloud, the order and the parent slot.
The next cloud at the deleted label reveals the first birth. Their
joint law fixes the conditional kernel used in the separation test. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Location
open CurvedRidge Menu
open Hard (ridgeRank DiffersAt)

abbrev ObservedNoise := DirectNoise two (ℝ × ℝ) (ℝ × ℝ) 1

/-- Three labels with two independent disc draws at every event. -/
def observedLaw : Measure ObservedNoise :=
  directLaw two prior (volume[|disc]) 1

instance : IsProbabilityMeasure observedLaw := by
  let := disc_probability
  unfold observedLaw
  infer_instance

variable {τ : ℝ} (hτ : 0 < τ)

def observedHistory : ObservedNoise → History (ℝ × ℝ) 1 :=
  directHistory two ridgeRank (propose univ) (physicalBallFit hτ) 1

def observedInput (ζ : ObservedNoise) : BirthInput := observedHistory hτ ζ 0

def observedBirth (ζ : ObservedNoise) : ℝ × ℝ :=
  (observedHistory hτ ζ 1).1 (victimRank ridgeRank (observedInput hτ ζ).1
    (observedInput hτ ζ).2.1)

private def readBirth (a : History (ℝ × ℝ) 1) : BirthInput × ℝ × ℝ :=
  (a 0,(a 1).1 (victimRank ridgeRank (a 0).1 (a 0).2.1))

private theorem measurable_readBirth : Measurable readBirth := by
  have hz : Measurable ridgeRank := RandomRank.measurable_scoreRank prior measurable_score
  have h₀ : Measurable fun a : History (ℝ × ℝ) 1 => a 0 := measurable_pi_apply 0
  have h₁ : Measurable fun a : History (ℝ × ℝ) 1 => a 1 := measurable_pi_apply 1
  have hv := (measurable_victimRank hz 1).comp (h₀.fst.prodMk h₀.snd.fst)
  exact h₀.prodMk ((measurable_from_prod_countable_left
    (f := fun p : (Label 1 → ℝ × ℝ) × Label 1 => p.1 p.2) measurable_pi_apply).comp
    (h₁.fst.prodMk hv))

private theorem implements_full : Implements full (volume[|disc]) (propose univ) :=
  ⟨measurable_joint_propose MeasurableSet.univ,full_propose_law⟩

theorem measurable_observedHistory : Measurable (observedHistory hτ) := by
  obtain ⟨S,_⟩ := ridge (m := 2) (by decide)
  exact measurable_directHistory S.lift (physicalBallFit hτ) implements_full 1

theorem measurable_observedInput : Measurable (observedInput hτ) :=
  (measurable_readBirth.comp (measurable_observedHistory hτ)).fst

theorem measurable_observedBirth : Measurable (observedBirth hτ) :=
  (measurable_readBirth.comp (measurable_observedHistory hτ)).snd

theorem observed_joint_law (D : Lift two prior ridgeRank (fun p _ => full.kernel p)) [D.Joint] :
    observedLaw.map (fun ζ => (observedInput hτ ζ,observedBirth hτ ζ)) =
      (targetLaw two prior 1).map (fun ζ => (birthInput ζ,
        D.targetBirth (physicalBallFit hτ) 1 ζ 1)) := by
  let := disc_probability
  have h := ((history_law D (physicalBallFit hτ) implements_full 1).comp measurable_readBirth).map_eq
  have he : readBirth ∘ nativeHistory D (physicalBallFit hτ) 1 =
      fun ζ => (birthInput ζ,D.targetBirth (physicalBallFit hτ) 1 ζ 1) := by
    funext ζ
    simp only [Function.comp_apply,readBirth,nativeHistory,birthInput,Lift.targetLive,
      Function.update_self,Lift.targetBirth,Nat.sub_self]
  rw [he] at h
  exact h.symm

/-- The two conditional kernels use the same disintegration of the same
joint measure. This identity holds at every input for this version. -/
theorem observed_condDistrib (D : Lift two prior ridgeRank (fun p _ => full.kernel p)) [D.Joint] :
    condDistrib (observedBirth hτ) (observedInput hτ) observedLaw =
      condDistrib (fun ζ => D.targetBirth (physicalBallFit hτ) 1 ζ 1)
        birthInput (targetLaw two prior 1) := by
  rw [condDistrib,condDistrib]
  congr 1
  exact observed_joint_law hτ D

/-- On a single measurable event of initial clouds, the conditional law
of the first direct birth differs in support from every prescribed menu
for every possible order and both parent choices. -/
theorem observed_all_parents {I : ℕ → Type*} [∀ l, Fintype (I l)]
    (K : ∀ l, I l → Kernel (ℝ × ℝ) (ℝ × ℝ)) (hτ : 0 < τ) :
    ∃ A : Set (Label 1 → ℝ × ℝ), MeasurableSet A ∧
      ENNReal.ofReal (1/262144) ≤ Measure.pi (fun _ : Label 1 => prior) A ∧
      ∀ X ∈ A, ∀ o : OrderCode 1, victimRank ridgeRank X o = 0 ∧
        ∀ i : Fin 2, ∀ l, DiffersAt (K l) (X ((victimRank ridgeRank X o).succAbove i))
          (ridgeRank (X (victimRank ridgeRank X o)))
          (condDistrib (observedBirth hτ) (observedInput hτ) observedLaw (X,o,i)) := by
  obtain ⟨S,_⟩ := ridge (m := 2) (by decide)
  rw [observed_condDistrib hτ S.lift]
  exact conditional_all_parents K S.lift hτ

end ParticleReview.Location
