module

public import ParticleMenuNative
public import ParticleConullWalk
import ParticleConullStable
import all ParticlePlateauSequence

/-! # Coupling the labelled target menu with its lifted adaptive row

All menu entries preserve a single conull set of seeds. At each event the
whole proposal block is fresh given the past. The order takes finitely many values.
For each fixed cloud, simultaneous agreement for those choices
allows selection from an uncountable family without an uncountable
intersection of conull events.
The argument needs no joint density for the cloud. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Menu
open Conull

variable {d : ℕ} {E : Type*} [MeasurableSpace E] {ι : Type}
  {M : Model d} {π : Measure E} {z : E → ℝ} {K : ι → Fin M.T → Kernel E E}

namespace Lift
variable (D : Lift M π z K)

/-- All schedules preserve a single conull set. The exceptional sets
for the event blocks may still depend on the parameter and seed. -/
class Stable : Prop where
  common : ∀ {p : Point d → Prop}, (∀ᵐ x ∂M.prior, p x) →
    ∃ A : Set (Point d), MeasurableSet A ∧ (∀ᵐ x ∂M.prior, x ∈ A) ∧
      (∀ x ∈ A, p x ∧ z (D.encode x) = M.mass x) ∧
      ∀ i, (D.presentation i).StableSeeds A

/-- A single stable set for every scheduled attempt and any extra conull
condition on the smooth states. Its construction closes the exceptional
set under all lifted transitions, including transitions on the diagonal. -/
theorem exists_stable [D.Stable] {p : Point d → Prop} (hp : ∀ᵐ x ∂M.prior, p x) :
    ∃ A : Set (Point d), MeasurableSet A ∧ (∀ᵐ x ∂M.prior, x ∈ A) ∧
      (∀ x ∈ A, p x ∧ z (D.encode x) = M.mass x) ∧
      ∀ i, (D.presentation i).StableSeeds A := by
  exact Stable.common hp

instance countableStable [Countable ι] : D.Stable := by
  constructor
  intro p hp
  let L := fun q : ι × Fin M.T => (D.schedule q.1).kernel q.2
  have hL (q) : IsMarkovKernel (L q) := (D.schedule q.1).markov q.2
  have hr (q) : (L q).IsReversible M.prior := D.reversible q.1 q.2
  have hgood := hp.and (D.rank_encode.and
    (ae_all_iff.mpr fun i => ae_all_iff.mpr (D.presentation i).intertwine))
  obtain ⟨A,hm,ha,hg,hs⟩ := exists_stable_of_reversible L hL hr hgood
  refine ⟨A,hm,ha,fun x hx => ⟨(hg x hx).1,(hg x hx).2.1⟩,?_⟩
  intro i x hx
  refine ⟨by rw [D.encode_eq,D.rank_eq]; exact (hg x hx).2.1,fun j => ?_⟩
  have hdraw : Measurable ((D.schedule i).draw j x) :=
    ((D.schedule i).measurable_draw j).comp (measurable_const.prodMk measurable_id)
  have he : ∀ᵐ y ∂(D.schedule i).kernel j x, y ∈ A := hs x hx (i,j)
  rw [← (D.schedule i).law j x] at he
  exact (ae_of_ae_map hdraw.aemeasurable he).and ((hg x hx).2.2 i j)

end Lift

section Next
variable [MeasurableSpace ι] [MeasurableEq E] (D : Lift M π z K) [D.Joint]
  (R : AdaptiveRule M) {A : Set (Point d)}

/-- Freeze one of the possible orders, but leave the cloud random.
Independence of the next event block then suffices for the selected
schedule. The order actually used can be substituted after this step. -/
private theorem coupled_next (hm : MeasurableSet A)
    (hA : ∀ i, (D.presentation i).StableSeeds A) (n k : ℕ)
    (choose : (Label n → Point d) → ι) (hc : Measurable choose) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, (∀ j, R.live n ω k j ∈ A) → ∀ i,
      let a := choose (R.live n ω k)
      (D.schedule a).eventBirth (R.live n ω k) (ω.2 k) i ∈ A ∧
      (D.presentation a).eventBirth (D.encode ∘ R.live n ω k) (ω.2 k) i =
        D.encode ((D.schedule a).eventBirth (R.live n ω k) (ω.2 k) i) := by
  let Z := (Label n → Point d) × EventNoise M.toSamplerData n
  let good (t : Z) : Prop := (∀ j, t.1 j ∈ A) → ∀ i,
    (D.schedule (choose t.1)).eventBirth t.1 t.2 i ∈ A ∧
    (D.presentation (choose t.1)).eventBirth (D.encode ∘ t.1) t.2 i =
      D.encode ((D.schedule (choose t.1)).eventBirth t.1 t.2 i)
  have hgood : MeasurableSet {z | good z} := by
    apply MeasurableSet.imp
    · rw [ofPred_forall]
      exact MeasurableSet.iInter fun j => hm.preimage ((measurable_pi_apply j).comp measurable_fst)
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    have hX : Measurable (fun t : Z => D.encode ∘ t.1) :=
      Measurable.of_eval fun j => D.measurable_encode.comp
        ((measurable_pi_apply j).comp measurable_fst)
    have hi : Measurable (fun t : Z => choose t.1) := hc.comp measurable_fst
    have he : Measurable (fun t : Z => (t.2,i)) := measurable_snd.prodMk measurable_const
    have hY := (Lift.Joint.smooth (D := D) n).comp
      (hi.prodMk (measurable_fst.prodMk he))
    have hT := (Lift.Joint.target (D := D) n).comp (hi.prodMk (hX.prodMk he))
    exact (hm.preimage hY).inter (measurableSet_eq_fun hT (D.measurable_encode.comp hY))
  have hf : Measurable (fun ω : Noise M.toSamplerData n => (R.live n ω k, ω.2 k)) :=
    (R.measurable_live n k).prodMk measurable_snd.eval
  have hprod := RankPresentation.past_map (Measure.pi fun _ : Label n => M.prior)
    (eventLaw M.toSamplerData n) k (R.measurable_live n k) (fun _ _ h0 hp => R.live_congr_history n k h0 hp)
  refine ae_of_ae_map (p := good) hf.aemeasurable ?_
  unfold runLaw
  rw [hprod, Measure.ae_prod_iff_ae_ae hgood]
  apply ae_of_all
  intro X
  by_cases hX : ∀ j, X j ∈ A
  · have he := (D.presentation (choose X)).eventBirth_encode_ae hm (hA (choose X)) X hX
    rw [D.encode_eq] at he
    filter_upwards [he] with e he
    exact fun _ => he
  · exact ae_of_all _ fun _ hx => (hX hx).elim

end Next

variable {A : Set (Point d)}

private theorem initial_good (ha : ∀ᵐ x ∂M.prior, x ∈ A) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ i, ω.1 i ∈ A := by
  apply ae_all_iff.mpr
  intro i
  have h : MeasurePreserving (fun ω : Noise M.toSamplerData n => ω.1 i)
      (runLaw M.toSamplerData n) M.prior :=
    (measurePreserving_eval (fun _ : Label n => M.prior) i).comp measurePreserving_fst
  exact h.quasiMeasurePreserving.ae ha

namespace Lift
variable [MeasurableSpace ι]
  (D : Lift M π z K) [D.Joint] (C : Selector E ι)

/-- Simultaneous equality of the labelled clouds and all the event data
needed for completed reports. Event j uses the cloud at j−1. -/
structure Agreement (n : ℕ) (ω : Noise M.toSamplerData n) : Prop where
  live : ∀ k, D.targetLive C n (D.inputs n ω) k = D.encode ∘ (D.rule C).live n ω k
  rank : ∀ k i, z (D.targetLive C n (D.inputs n ω) k i) = M.mass ((D.rule C).live n ω k i)
  victim : ∀ k, victimRank z (D.targetLive C n (D.inputs n ω) k) (ω.2 k).1 =
    NestedSampling.victim M.toSamplerData ((D.rule C).live n ω k) (ω.2 k).1
  birth : ∀ j, D.targetBirth C n (D.inputs n ω) j = D.encode ((D.rule C).birth n ω j)
  deleted : ∀ j, D.targetDeleted C n (D.inputs n ω) j = D.encode ((D.rule C).deleted n ω j)
  select : ∀ k, (D.rule C).select n k ((D.rule C).live n ω k) (ω.2 k).1 =
    D.schedule (C.c n k (D.targetLive C n (D.inputs n ω) k) (ω.2 k).1)

variable [MeasurableEq E] [D.Stable]

/-- Agreement and preservation of any additional conull property on one
event throughout the run, including births and deletions at every index. -/
theorem agreement_ae_of_conull {p : Point d → Prop} (hp : ∀ᵐ x ∂M.prior, p x) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, D.Agreement C n ω ∧
      ∀ k, (∀ i, p ((D.rule C).live n ω k i)) ∧
        p ((D.rule C).birth n ω (k+1)) ∧ p ((D.rule C).deleted n ω (k+1)) := by
  obtain ⟨A,hm,ha,hg,hA⟩ := D.exists_stable hp
  let R := D.rule C
  filter_upwards [initial_good ha n, ae_all_iff.mpr fun k =>
    ae_all_iff.mpr fun o : OrderCode n =>
      coupled_next D R hm hA n k (fun X => C.c n k (D.encode ∘ X) o)
        ((D.measurable_selection C n k).comp (measurable_id.prodMk measurable_const))] with ω h0 he
  let X := R.live n ω
  let i := fun k => C.c n k (D.encode ∘ X k) (ω.2 k).1
  let v := fun k => NestedSampling.victim M.toSamplerData (X k) (ω.2 k).1
  have hX (k : ℕ) : ∀ j, X k j ∈ A := by
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro j
      change Function.update (X k) (v k) (R.eventBirth k (X k) (ω.2 k)) j ∈ A
      rw [Function.update_apply]
      split
      · exact (he k (ω.2 k).1 ih (v k)).1
      · exact ih j
  have hr (k) (j) : z (D.encode (X k j)) = M.mass (X k j) := (hg _ (hX k j)).2
  have hv (k) : victimRank z (D.encode ∘ X k) (ω.2 k).1 = v k := by
    rw [D.victimRank_eq (i k),← D.encode_eq (i k)]
    apply (D.presentation (i k)).victim_encode
    intro j
    rw [D.encode_eq,D.rank_eq]
    exact hr k j
  have hb (k) : D.targetEventBirth C k (D.encode ∘ X k) (ω.2 k) =
      D.encode (R.eventBirth k (X k) (ω.2 k)) := by
    rw [targetEventBirth,hv]
    have h := (he k (ω.2 k).1 (hX k) (v k)).2
    exact h
  have hl (k) : D.targetLive C n (D.inputs n ω) k = D.encode ∘ X k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [targetLive,ih]
      change Function.update (D.encode ∘ X k) (victimRank z (D.encode ∘ X k) (ω.2 k).1)
        (D.targetEventBirth C k (D.encode ∘ X k) (ω.2 k)) = _
      rw [hv,hb]
      exact (Function.comp_update ..).symm
  refine ⟨⟨hl,fun k j => by rw [hl]; exact hr k j, fun k => by rw [hl]; exact hv k,?_,?_,?_⟩,?_⟩
  · intro j
    rw [targetBirth,hl]
    exact hb (j-1)
  · intro j
    rw [targetDeleted,hl]
    change D.encode (X (j-1) (victimRank z (D.encode ∘ X (j-1)) (ω.2 (j-1)).1)) = _
    rw [hv]
    rfl
  · intro k
    rw [hl]
    rfl
  · intro k
    exact ⟨fun j => (hg _ (hX k j)).1,(hg _ (he k (ω.2 k).1 (hX k) (v k)).1).1,
      (hg _ (hX k (v k))).1⟩

theorem agreement_ae (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, D.Agreement C n ω :=
  (D.agreement_ae_of_conull C (p := fun _ => True) (ae_of_all _ fun _ => trivial) n).mono
    fun _ h => h.1

end Lift
end ParticleReview.Menu
