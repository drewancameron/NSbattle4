module

public import ParticleLocationConditional
public import ParticleLocationPatterns
public import ParticleLocationCloud

/-! # The first native birth after two strict attempts

Condition on the initial cloud, order and chosen parent. On the stated
event every finite menu in the preassigned countable collection misses
the positivity of some measurable set strictly below the victim rank.
The weights and diagnostic set may depend on the revealed information. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Location
open CurvedRidge Menu
open Hard (core ridgeRank DiffersAt)

variable {τ : ℝ} {I : ℕ → Type*} [∀ l, Fintype (I l)] (K : ∀ l, I l → Kernel (ℝ × ℝ) (ℝ × ℝ))
    (D : Lift two prior ridgeRank (fun p _ => full.kernel p)) (hτ : 0 < τ)

include hτ in
theorem birth_cloud :
    ∃ A : Set (Label 1 → ℝ × ℝ), MeasurableSet A ∧
      ENNReal.ofReal (1/262144) ≤ Measure.pi (fun _ : Label 1 => prior) A ∧
      ∀ X ∈ A, ∀ o : OrderCode 1, victimRank ridgeRank X o = 0 ∧
        (victimRank ridgeRank X o).succAbove 0 = 1 ∧
        ∀ l, DiffersAt (K l) (X 1) (ridgeRank (X 0)) (birthLaw D hτ X o 0) := by
  let U := {u | r (bandTime (3/8)) ≤ ridgeRank u}
  let Q := fun u x y => ∀ l, seedFailure (K l) hτ (ridgeRank u) x y
  have hz : Measurable ridgeRank := RandomRank.measurable_scoreRank prior measurable_score
  have hu : MeasurableSet U := measurableSet_le measurable_const hz
  have hq : MeasurableSet {t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ × ℝ | Q t.1 t.2.1 t.2.2} := by
    unfold Q
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun l => (measurable_seedFailure (K l) hτ).preimage
      ((hz.comp measurable_fst).prodMk measurable_snd)
  have hsec (u) (hu : u ∈ U) (x) (hx : x ∈ core) : ∀ᵐ y ∂prior, Q u x y :=
    ae_all_iff.mpr fun l => seed_avoids (K l) hx hτ hu
  let A := {X : Label 1 → ℝ × ℝ | X 0 ∈ U ∧ X 1 ∈ core ∧ X 2 ∈ core ∧ Q (X 0) (X 1) (X 2)}
  have hm : MeasurableSet A := measurable_cloud (Q := Q) hu hq
  refine ⟨A,hm,Hard.cloud_bound.trans (cloud_mass (Q := Q) hu hq hsec),?_⟩
  rintro X ⟨hw,hx,hy,hf⟩ o
  have h1 : ridgeRank (X 1) < ridgeRank (X 0) := (Hard.core_rank hx).trans_le hw
  have h2 : ridgeRank (X 2) < ridgeRank (X 0) := (Hard.core_rank hy).trans_le hw
  have hv := Hard.first_deleted h1 h2 o
  have hp := Hard.first_parent h1 h2 o
  refine ⟨hv,hp,fun l => ?_⟩
  have he := birthLaw_eq D hτ X o 0
  dsimp only at he
  rw [hp,hv,Hard.pair_fit hτ h1 h2 o] at he
  rw [he]
  exact (hf l).differs

theorem first_birth_not_mixture :
    ∃ B : Set (TargetNoise two (ℝ × ℝ) 1), MeasurableSet B ∧
      ENNReal.ofReal (1/524288) ≤ targetLaw two prior 1 B ∧
      ∀ ζ ∈ B, ∀ l,
        let o := (ζ.2 0).1
        let i := (ζ.2 0).2.1
        let v := victimRank ridgeRank ζ.1 o
        DiffersAt (K l) (ζ.1 (v.succAbove i)) (ridgeRank (ζ.1 v)) (birthLaw D hτ ζ.1 o i) := by
  obtain ⟨A,hm,ha,hf⟩ := birth_cloud K D hτ
  obtain ⟨B,hB,hb,he⟩ := Hard.parent_event two hm ha
  refine ⟨B,hB,hb,fun ζ hζ l => ?_⟩
  obtain ⟨hx,hi⟩ := he ζ hζ
  obtain ⟨hv,hp,h⟩ := hf ζ.1 hx (ζ.2 0).1
  dsimp only
  rw [hi,hp,hv]
  exact h l

theorem conditional_not_mixture [D.Joint] :
    let μ := targetLaw two prior 1
    let Z := fun ζ => D.targetBirth (physicalBallFit hτ) 1 ζ 1
    ∃ B : Set (TargetNoise two (ℝ × ℝ) 1), MeasurableSet B ∧
      ENNReal.ofReal (1/524288) ≤ μ B ∧
      ∀ᵐ ζ ∂μ, ζ ∈ B → ∀ l,
        let v := victimRank ridgeRank ζ.1 (ζ.2 0).1
        DiffersAt (K l) (ζ.1 (v.succAbove (ζ.2 0).2.1)) (ridgeRank (ζ.1 v))
          (condDistrib Z birthInput μ (birthInput ζ)) := by
  intro μ Z
  obtain ⟨B,hm,hb,h⟩ := first_birth_not_mixture K D hτ
  refine ⟨B,hm,hb,?_⟩
  filter_upwards [condDistrib_birth D hτ] with ζ hζ
  intro hB l
  dsimp only [μ,Z]
  rw [show condDistrib (fun ξ => D.targetBirth (physicalBallFit hτ) 1 ξ 1)
    birthInput (targetLaw two prior 1) (birthInput ζ) = _ from hζ]
  exact h ζ hB l

end ParticleReview.Location
