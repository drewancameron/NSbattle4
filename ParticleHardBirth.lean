module

public import ParticleHardAttempt
public import ParticleHardMeasurable
public import ParticleHardEvent

/-! # An obstruction at the actual parent and realised strict cut

With three initial labels and one attempt the first birth law, after
fixing the initial cloud, deletion order and random parent, is the
pushforward of the independent attempt. On a measurable event of
positive probability no nonnegative weights from any of a prescribed
countable collection of finite menus can even match its positive sets.
The separating set avoids the parent and passes the actual strict test. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
open scoped ENNReal
namespace ParticleReview.Hard
open CurvedRidge Menu

abbrev ridgeRank := RandomRank.scoreRank prior score

variable {τ : ℝ} {ι : Type*} [Fintype ι]

/-- The set can be chosen after the weights. All its points are strictly
admissible, so applying the same rank test to the menu makes no difference. -/
def DiffersAt (K : ι → Kernel (ℝ × ℝ) (ℝ × ℝ)) (a : ℝ × ℝ) (c : ℝ)
    (μ : Measure (ℝ × ℝ)) : Prop :=
  ∀ w : ι → ℝ≥0∞, ∃ V : Set (ℝ × ℝ), MeasurableSet V ∧ a ∉ V ∧
    V ⊆ band (3/8) ∧ V ⊆ {b | ridgeRank b < c} ∧
    ¬ (0 < μ V ↔ 0 < (∑ j, w j • K j a) V)

theorem seedFailure.differs {K : ι → Kernel (ℝ × ℝ) (ℝ × ℝ)} {hτ : 0 < τ}
    {a b : ℝ × ℝ} (h : seedFailure K hτ a b) {c : ℝ} (hc : r (bandTime (3/8)) ≤ c) :
    DiffersAt K a c (strictLaw ridgeRank c a (move (Gate.shape hτ (pair a b)) a)) := by
  classical
  intro w
  by_contra hn
  refine h ⟨w,fun V hv hV ha => ?_⟩
  let S := {x | ridgeRank x < r (bandTime (3/8))}
  have hz : Measurable ridgeRank := RandomRank.measurable_scoreRank prior measurable_score
  have hm : MeasurableSet (V ∩ S) := hv.measurableSet.inter (measurableSet_lt hz measurable_const)
  have hac : a ∉ V ∩ S := fun ha' => ha ha'.1
  have hs : V ∩ S ⊆ {x | ridgeRank x < c} := fun x hx => lt_of_lt_of_le hx.2 hc
  by_contra hh
  apply hn
  refine ⟨V ∩ S,hm,hac,inter_subset_left.trans hV,hs,?_⟩
  rw [strictLaw_apply hz hm hac,inter_eq_self_of_subset_left hs]
  have he : move (Gate.shape hτ (pair a b)) a (V ∩ S) =
      move (Gate.shape hτ (pair a b)) a V := move_cut _ le_rfl hv hV ha
  rw [he]
  exact hh

abbrev one := Plateau.witness 1 zero_lt_one

/-- Fix the cloud and discrete choices, then integrate the original
one-attempt noise. This is the first birth, including both rejection rules. -/
def birthLaw (D : Lift one prior ridgeRank (Gate.base zero_lt_one (ballBase 1)))
    (hτ : 0 < τ) (X : Label 1 → ℝ × ℝ) (o : OrderCode 1) (i : Fin 2) :
    Measure (ℝ × ℝ) :=
  (Measure.pi fun _ : Fin 1 => one.toSamplerData.proposal.prod unitDraw).map
    (fun e => (D.screened ellipsoid).targetEventBirth (physicalBallFit hτ) 0 X (o,i,e))

variable {I : ℕ → Type*} [∀ l, Fintype (I l)] (K : ∀ l, I l → Kernel (ℝ × ℝ) (ℝ × ℝ))

/-- Before the parent draw, every fresh order removes label zero and
leaves label one as the first available parent on this event. -/
theorem birth_cloud (D : Lift one prior ridgeRank (Gate.base zero_lt_one (ballBase 1)))
    (hτ : 0 < τ) :
    ∃ A : Set (Label 1 → ℝ × ℝ), MeasurableSet A ∧
      ENNReal.ofReal (1/262144) ≤ Measure.pi (fun _ : Label 1 => prior) A ∧
      ∀ X ∈ A, ∀ o : OrderCode 1, victimRank ridgeRank X o = 0 ∧
        (victimRank ridgeRank X o).succAbove 0 = 1 ∧
        ∀ l, DiffersAt (K l) (X 1) (ridgeRank (X 0)) (birthLaw D hτ X o 0) := by
  let U := {c | r (bandTime (3/8)) ≤ ridgeRank c}
  let Q := fun a b => ∀ l, seedFailure (K l) hτ a b
  have hu : MeasurableSet U := measurableSet_le measurable_const
    (RandomRank.measurable_scoreRank prior measurable_score)
  have hcore : MeasurableSet core := measurableSet_Ioo.prod measurableSet_Ioo
  have hq (a) (ha : a ∈ core) : ∀ᵐ b ∂prior, Q a b :=
    ae_all_iff.mpr fun l => seed_avoids (K l) ha hτ
  let A := {X : Label 1 → ℝ × ℝ | X 0 ∈ U ∧ X 1 ∈ core ∧ X 2 ∈ core ∧ Q (X 1) (X 2)}
  have hm : MeasurableSet A := by
    have hrel : MeasurableSet {X : Label 1 → ℝ × ℝ | Q (X 1) (X 2)} := by
      unfold Q
      rw [ofPred_forall]
      have hpair : Measurable (fun X : Label 1 → ℝ × ℝ => (X 1,X 2)) :=
        (measurable_pi_apply 1).prodMk (measurable_pi_apply 2)
      exact MeasurableSet.iInter fun l => (measurable_seedFailure (K l) hτ).preimage hpair
    exact (measurable_pi_apply 0 hu).inter ((measurable_pi_apply 1 hcore).inter
      ((measurable_pi_apply 2 hcore).inter hrel))
  have hl := cloud_bound.trans (cloud_mass (P := fun _ => True)
    (ae_of_all _ fun _ => trivial) hq hu)
  simp only [true_and] at hl
  refine ⟨A,hm,hl,?_⟩
  rintro X ⟨hc,ha,hb,hq'⟩ o
  have h1 : ridgeRank (X 1) < ridgeRank (X 0) := (core_rank ha).trans_le hc
  have h2 : ridgeRank (X 2) < ridgeRank (X 0) := (core_rank hb).trans_le hc
  have hv := first_deleted h1 h2 o
  have hp := first_parent h1 h2 o
  refine ⟨hv,hp,fun l => ?_⟩
  have he := event_birth_law D hτ 0 X o 0
  change birthLaw D hτ X o 0 = strictLaw ridgeRank (ridgeRank (X (victimRank ridgeRank X o)))
    (X ((victimRank ridgeRank X o).succAbove 0))
    (move ((physicalBallFit hτ).c 1 0 X o) (X ((victimRank ridgeRank X o).succAbove 0))) at he
  rw [hp,hv,pair_fit hτ h1 h2 o] at he
  rw [he]
  exact (hq' l).differs hc

/-- The selected parent is the one actually indexed by the event block.
The weights may now depend on the cloud, order, chosen parent and cut. -/
theorem first_birth_not_mixture (D : Lift one prior ridgeRank (Gate.base zero_lt_one (ballBase 1)))
    (hτ : 0 < τ) :
    ∃ B : Set (TargetNoise one (ℝ × ℝ) 1), MeasurableSet B ∧
      ENNReal.ofReal (1/524288) ≤ targetLaw one prior 1 B ∧
      ∀ ζ ∈ B, ∀ l,
        let o := (ζ.2 0).1
        let i := (ζ.2 0).2.1
        let v := victimRank ridgeRank ζ.1 o
        DiffersAt (K l) (ζ.1 (v.succAbove i)) (ridgeRank (ζ.1 v)) (birthLaw D hτ ζ.1 o i) := by
  obtain ⟨A,hm,ha,hf⟩ := birth_cloud K D hτ
  obtain ⟨B,hB,hb,he⟩ := parent_event one hm ha
  refine ⟨B,hB,hb,fun ζ hζ l => ?_⟩
  obtain ⟨hx,hi⟩ := he ζ hζ
  obtain ⟨hv,hp,h⟩ := hf ζ.1 hx (ζ.2 0).1
  dsimp only
  rw [hi,hp,hv]
  exact h l

end ParticleReview.Hard
