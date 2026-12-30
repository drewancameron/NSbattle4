module

public import ParticleConullLift
public import ParticleAdaptiveRows
import ConditionalBirth

/-! # Adaptive selection from a family of moves on the target state space

Event k+1 chooses one whole schedule from the labelled target cloud after
k replacements and the fresh deletion order. It cannot inspect the seed
index or proposal block. Each presentation draws its prescribed target
proposal at every state. A rejected attempt leaves the current state in
place, including when that state is a surviving copy on the boundary. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Menu
open Conull

variable {d n : ℕ} {E : Type*} [MeasurableSpace E] {ι : Type}

/-- An arbitrary measurable target decision, allowed to depend on the row
size and event index. No continuity of the decision is imposed. -/
structure Selector (E : Type*) (ι : Type) [MeasurableSpace E] [MeasurableSpace ι] where
  c : (n k : ℕ) → (Label n → E) → OrderCode n → ι
  measurable : ∀ n k, Measurable (Function.uncurry (c n k))

/-- Simultaneous lifts with a single reporting map and rank. -/
structure Lift (M : Model d) (π : Measure E) (z : E → ℝ) (K : ι → Fin M.T → Kernel E E) where
  encode : Point d → E
  measurable_encode : Measurable encode
  map_prior : M.prior.map encode = π
  rank_encode : ∀ᵐ x ∂M.prior, z (encode x) = M.mass x
  schedule : ι → RefreshSchedule M
  presentation : ∀ i, Presentation (schedule i) E
  encode_eq : ∀ i, (presentation i).encode = encode
  realizes : ∀ i, (presentation i).Realizes π z (K i)
  reversible : ∀ i, (schedule i).Reversible

section Existence
variable (M : Model d) [StandardBorelSpace E]

/-- Fix the representation once before lifting any member of the menu. -/
theorem exists_lift_of_encoding (π : Measure E) (z : E → ℝ) (hz : Measurable z)
    (e : Point d → E) (he : Measurable e) (hp : M.prior.map e = π)
    (hr : ∀ᵐ x ∂M.prior, z (e x) = M.mass x)
    (K : ι → Fin M.T → Kernel E E) (hK : ∀ i j, IsMarkovKernel (K i j))
    (hrev : ∀ i j, (K i j).IsReversible π) :
    ∃ D : Lift M π z K, D.encode = e := by
  subst π
  choose S P heq hreal hs using fun i =>
    Conull.exists_lift M e he z hz hr (K i) (hK i) (hrev i)
  exact ⟨⟨e,he,rfl,hr,S,P,heq,hreal,hs⟩,rfl⟩

theorem exists_lift (hM : HasUniform M) (π : Measure E) [IsProbabilityMeasure π]
    (z : E → ℝ) (hz : Measurable z) (hu : π.map z = unitDraw)
    (K : ι → Fin M.T → Kernel E E) (hK : ∀ i j, IsMarkovKernel (K i j))
    (hrev : ∀ i j, (K i j).IsReversible π) :
    Nonempty (Lift M π z K) := by
  obtain ⟨e,he,hp,hr⟩ := exists_encoding M hM π z hz hu
  obtain ⟨D,_⟩ := exists_lift_of_encoding M π z hz e he hp hr K hK hrev
  exact ⟨D⟩

end Existence

abbrev TargetNoise (M : Model d) (E : Type*) (n : ℕ) := Presentation.TargetNoise M E n

/-- The target initial cloud is iid and independent of all event blocks. -/
def targetLaw (M : Model d) (π : Measure E) (n : ℕ) : Measure (TargetNoise M E n) :=
  (Measure.pi fun _ : Label n => π).prod
    (Measure.infinitePi fun _ : ℕ => eventLaw M.toSamplerData n)

instance (M : Model d) (π : Measure E) [IsProbabilityMeasure π] (n : ℕ) :
    IsProbabilityMeasure (targetLaw M π n) := by unfold targetLaw; infer_instance

variable {M : Model d} {π : Measure E} {z : E → ℝ} {K : ι → Fin M.T → Kernel E E}

/-- Delete the first label in the fresh order among maximizers of rank z.
With score atoms the carried uniform already enters z before this tie break. -/
def victimRank (z : E → ℝ) (X : Label n → E) (o : OrderCode n) : Label n := by
  classical
  let σ := decodeOrder n o
  let f := fun i => 1 - z (X (σ i))
  let a := Finset.univ.inf' Finset.univ_nonempty f
  let ties := Finset.univ.filter (fun i => f i = a)
  have h : ties.Nonempty := by
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, he.symm⟩⟩
  exact σ (ties.min' h)

namespace Lift
variable (D : Lift M π z K)

theorem rank_eq (i : ι) : (D.presentation i).rank = z := (D.realizes i).2.1

/-- Exact attempted destination law, including exceptional seeds. -/
theorem draw_law (i : ι) (j : Fin M.T) (y : E) :
    (M.toSamplerData.proposal.prod unitDraw).map ((D.presentation i).draw j y) = K i j y :=
  (D.realizes i).2.2 j y

def inputs (n : ℕ) (ω : Noise M.toSamplerData n) : TargetNoise M E n :=
  (D.encode ∘ ω.1,ω.2)

theorem measurePreserving_inputs (n : ℕ) :
    MeasurePreserving (D.inputs n) (runLaw M.toSamplerData n) (targetLaw M π n) := by
  have h : MeasurePreserving (fun X : Label n → Point d => D.encode ∘ X)
      (Measure.pi fun _ => M.prior) (Measure.pi fun _ => π) := by
    refine ⟨Measurable.of_eval fun i => D.measurable_encode.comp (measurable_pi_apply i), ?_⟩
    conv_rhs => rw [← D.map_prior]
    exact Measure.pi_map_pi (μ := fun _ : Label n => M.prior) (f := fun _ => D.encode)
      (fun _ => D.measurable_encode.aemeasurable)
  exact h.prod (MeasurePreserving.id (Measure.infinitePi fun _ : ℕ => eventLaw M.toSamplerData n))

theorem victimRank_eq (i : ι) (X : Label n → E) (o : OrderCode n) :
    victimRank z X o = (D.presentation i).victim X o := by
  conv_lhs => rw [← D.rank_eq i]
  rfl

variable [MeasurableSpace ι] (C : Selector E ι)

def targetEventBirth (k : ℕ) (X : Label n → E) (b : EventNoise M.toSamplerData n) : E :=
  (D.presentation (C.c n k X b.1)).eventBirth X b (victimRank z X b.1)

/-- The target process reads only the target cloud and native event noise.
All labels other than the victim keep their previous state. -/
def targetLive (n : ℕ) (ζ : TargetNoise M E n) : ℕ → Label n → E
  | 0 => ζ.1
  | k+1 =>
    let X := targetLive n ζ k
    let b := ζ.2 k
    Function.update X (victimRank z X b.1) (D.targetEventBirth C k X b)

def targetBirth (n : ℕ) (ζ : TargetNoise M E n) (j : ℕ) : E :=
  D.targetEventBirth C (j-1) (D.targetLive C n ζ (j-1)) (ζ.2 (j-1))

def targetDeleted (n : ℕ) (ζ : TargetNoise M E n) (j : ℕ) : E :=
  let X := D.targetLive C n ζ (j-1)
  X (victimRank z X (ζ.2 (j-1)).1)

theorem measurable_selection (n k : ℕ) :
    Measurable (fun p : (Label n → Point d) × OrderCode n => C.c n k (D.encode ∘ p.1) p.2) := by
  have hX : Measurable (fun p : (Label n → Point d) × OrderCode n => D.encode ∘ p.1) :=
    Measurable.of_eval fun j => D.measurable_encode.comp ((measurable_pi_apply j).comp measurable_fst)
  exact (C.measurable n k).comp (hX.prodMk measurable_snd)

section CountableFamily
variable [Countable ι] [MeasurableSingletonClass ι]

private theorem measurable_choice {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    {i : Ω → ι} (hi : Measurable i) (f : ι → Ω → F) (hf : ∀ j, Measurable (f j)) :
    Measurable (fun x => f (i x) x) :=
  (measurable_from_prod_countable_left (f := fun p : Ω × ι => f p.2 p.1) hf).comp
    (measurable_id.prodMk hi)

end CountableFamily

/-- Joint measurability permits the selector to range over an uncountable
family. Both maps use the same event block, including the seed index. -/
class Joint : Prop where
  smooth : ∀ n, Measurable (fun t : ι × (Label n → Point d) × EventNoise M.toSamplerData n × Label n =>
    (D.schedule t.1).eventBirth t.2.1 t.2.2.1 t.2.2.2)
  target : ∀ n, Measurable (fun t : ι × (Label n → E) × EventNoise M.toSamplerData n × Label n =>
    (D.presentation t.1).eventBirth t.2.1 t.2.2.1 t.2.2.2)

instance countableJoint [Countable ι] [MeasurableSingletonClass ι] : D.Joint where
  smooth n := measurable_choice
    (Ω := ι × (Label n → Point d) × EventNoise M.toSamplerData n × Label n)
    (i := Prod.fst) measurable_fst
    (fun i t => (D.schedule i).eventBirth t.2.1 t.2.2.1 t.2.2.2)
    (fun i => (D.schedule i).measurable_eventBirth measurable_snd.fst
      measurable_snd.snd.fst measurable_snd.snd.snd)
  target n := measurable_choice
    (Ω := ι × (Label n → E) × EventNoise M.toSamplerData n × Label n)
    (i := Prod.fst) measurable_fst
    (fun i t => (D.presentation i).eventBirth t.2.1 t.2.2.1 t.2.2.2)
    (fun i => (D.presentation i).measurable_eventBirth measurable_snd.fst
      measurable_snd.snd.fst measurable_snd.snd.snd)

variable [D.Joint]

set_option maxHeartbeats 900000 in
/-- Lift the selector by evaluating it on the encoded cloud. -/
def rule : AdaptiveRule M where
  select n k X o := D.schedule (C.c n k (D.encode ∘ X) o)
  measurable_eventBirth n k := by
    let Ω := (Label n → Point d) × EventNoise M.toSamplerData n
    have hi : Measurable (fun p : Ω => C.c n k (D.encode ∘ p.1) p.2.1) :=
      (D.measurable_selection C n k).comp (measurable_fst.prodMk measurable_snd.fst)
    have hv : Measurable (fun t : Ω => victim M.toSamplerData t.1 t.2.1) :=
      (measurable_victim M.toSamplerData n).comp (measurable_fst.prodMk measurable_snd.fst)
    have hm : Measurable (fun p : Ω =>
        (C.c n k (D.encode ∘ p.1) p.2.1, p.1, p.2, victim M.toSamplerData p.1 p.2.1)) :=
      hi.prodMk (measurable_fst.prodMk (measurable_snd.prodMk hv))
    have h := (Joint.smooth (D := D) n).comp hm
    simp only [Function.comp_def] at h
    exact h

theorem rule_select (k : ℕ) (X : Label n → Point d) (o : OrderCode n) :
    (D.rule C).select n k X o = D.schedule (C.c n k (D.encode ∘ X) o) := rfl

omit [D.Joint] in
include D C in
theorem measurable_targetVictim {Ω : Type*} [MeasurableSpace Ω] (k : ℕ)
    {X : Ω → Label n → E} {o : Ω → OrderCode n} (hX : Measurable X) (ho : Measurable o) :
    Measurable (fun ω => victimRank z (X ω) (o ω)) := by
  cases isEmpty_or_nonempty Ω with
  | inl h => exact measurable_of_empty _
  | inr h =>
    obtain ⟨w⟩ := h
    let i := C.c n k (X w) (o w)
    simp_rw [D.victimRank_eq i]
    exact ((D.presentation i).measurable_victim n).comp (hX.prodMk ho)

theorem measurable_targetEventBirth {Ω : Type*} [MeasurableSpace Ω] (k : ℕ)
    {X : Ω → Label n → E} {b : Ω → EventNoise M.toSamplerData n}
    (hX : Measurable X) (hb : Measurable b) :
    Measurable (fun ω => D.targetEventBirth C k (X ω) (b ω)) :=
  (Joint.target (D := D) n).comp (((C.measurable n k).comp (hX.prodMk hb.fst)).prodMk
    (hX.prodMk (hb.prodMk (D.measurable_targetVictim C k hX hb.fst))))

theorem measurable_targetLive (n k : ℕ) : Measurable (fun ζ => D.targetLive C n ζ k) := by
  induction k with
  | zero => exact measurable_fst
  | succ k ih =>
    have hb : Measurable (fun ζ : TargetNoise M E n => ζ.2 k) := measurable_snd.eval
    apply Measurable.of_eval
    intro j
    simp only [targetLive,Function.update_apply]
    exact Measurable.ite (measurableSet_eq_fun measurable_const (D.measurable_targetVictim C k ih hb.fst))
      (D.measurable_targetEventBirth C k ih hb) ih.eval

theorem measurable_targetBirth (n j : ℕ) : Measurable (fun ζ => D.targetBirth C n ζ j) :=
  D.measurable_targetEventBirth C (j-1) (D.measurable_targetLive C n (j-1)) measurable_snd.eval

theorem measurable_targetDeleted (n j : ℕ) : Measurable (fun ζ => D.targetDeleted C n ζ j) := by
  have hX := D.measurable_targetLive C n (j-1)
  have hi := D.measurable_targetVictim C (j-1) hX
    (((measurable_pi_apply (j-1)).comp measurable_snd).fst)
  exact (measurable_from_prod_countable_left (f := fun p : (Label n → E) × Label n => p.1 p.2)
    measurable_pi_apply).comp (hX.prodMk hi)

end Lift
end ParticleReview.Menu
