module

public import RankNativeRows
public import RankLift

/-! # Targets with rank agreement almost surely

The law starts from the encoded prior. Both the rank and the attempted
coupling may fail on exceptional sets. Rejection retains the entire target
state and the priority order still distinguishes equal ranks. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Conull

structure Presentation {d : ℕ} {M : Model d} (S : RefreshSchedule M)
    (E : Type*) [MeasurableSpace E] where
  encode : Point d → E
  measurable_encode : Measurable encode
  rank : E → ℝ
  measurable_rank : Measurable rank
  rank_encode : ∀ᵐ x ∂M.prior, rank (encode x) = M.mass x
  draw : Fin M.T → E → Point d × ℝ → E
  measurable_draw : ∀ i, Measurable (Function.uncurry (draw i))
  intertwine : ∀ i, ∀ᵐ x ∂M.prior, ∀ᵐ w ∂(M.toSamplerData.proposal.prod unitDraw),
    draw i (encode x) w = encode (S.draw i x w)

namespace Presentation
variable {d n : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
  [MeasurableSpace E] (P : Presentation S E)

def prior : Measure E := M.prior.map P.encode

instance : IsProbabilityMeasure P.prior :=
  ⟨by rw [prior, Measure.map_apply P.measurable_encode MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

def likelihood (x : E) : ℝ := 1 - P.rank x

theorem measurable_likelihood : Measurable P.likelihood :=
  measurable_const.sub P.measurable_rank

def Realizes (π : Measure E) (r : E → ℝ) (K : Fin M.T → Kernel E E) : Prop :=
  P.prior = π ∧ P.rank = r ∧ ∀ i y,
    (M.toSamplerData.proposal.prod unitDraw).map (P.draw i y) = K i y

def live (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : Label n → E :=
  P.encode ∘ S.live n ω k

def birth (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) : E :=
  P.encode (S.birth n ω j)

/-- The least permutation index among all minimizers of the target likelihood. -/
def victim (X : Label n → E) (o : OrderCode n) : Label n := by
  classical
  let σ := decodeOrder n o
  let f := fun i => P.likelihood (X (σ i))
  let a := Finset.univ.inf' Finset.univ_nonempty f
  let ties := Finset.univ.filter (fun i => f i = a)
  have h : ties.Nonempty := by
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, he.symm⟩⟩
  exact σ (ties.min' h)

/-- The likelihood test is strict even when the seed is on the deleted level. -/
def step (i : Fin M.T) (level : ℝ) (x : E) (e : Point d × ℝ) : E :=
  let y := P.draw i x e
  if level < P.likelihood y then y else x

/-- The next attempt uses the current position, also after a rejection. -/
def walk (level : ℝ) (x : E) (steps : Fin M.T → Point d × ℝ) : E :=
  (List.finRange M.T).foldl (fun z i => P.step i level z (steps i)) x

def eventBirth (X : Label n → E) (e : EventNoise M.toSamplerData n) (i : Label n) : E :=
  P.walk (P.likelihood (X i)) (X (i.succAbove e.2.1)) e.2.2

theorem measurable_live (n k : ℕ) : Measurable (fun ω => P.live n ω k) :=
  Measurable.of_eval fun i => P.measurable_encode.comp
    ((measurable_pi_apply i).comp (S.measurable_live n k))

theorem measurable_birth (n j : ℕ) : Measurable (fun ω => P.birth n ω j) :=
  P.measurable_encode.comp (S.measurable_birth n j)

/-- The target initial cloud is iid and independent of all original event blocks. -/
theorem measurePreserving_encode_runLaw (n : ℕ) :
    MeasurePreserving (fun ω : Noise M.toSamplerData n => (P.encode ∘ ω.1, ω.2))
      (runLaw M.toSamplerData n)
      ((Measure.pi fun _ : Label n => P.prior).prod
        (Measure.infinitePi fun _ : ℕ => eventLaw M.toSamplerData n)) := by
  have h : MeasurePreserving (fun X : Label n → Point d => P.encode ∘ X)
      (Measure.pi fun _ => M.prior) (Measure.pi fun _ => P.prior) := by
    refine ⟨Measurable.of_eval fun i => P.measurable_encode.comp (measurable_pi_apply i), ?_⟩
    exact Measure.pi_map_pi (μ := fun _ : Label n => M.prior) (f := fun _ => P.encode)
      (fun _ => P.measurable_encode.aemeasurable)
  exact h.prod (MeasurePreserving.id (Measure.infinitePi fun _ : ℕ => eventLaw M.toSamplerData n))

abbrev TargetNoise (M : Model d) (E : Type*) (n : ℕ) :=
  (Label n → E) × (ℕ → EventNoise M.toSamplerData n)

def targetLaw (n : ℕ) : Measure (TargetNoise M E n) :=
  (Measure.pi fun _ : Label n => P.prior).prod
    (Measure.infinitePi fun _ : ℕ => eventLaw M.toSamplerData n)

instance (n : ℕ) : IsProbabilityMeasure (P.targetLaw n) := by
  unfold targetLaw
  infer_instance

def inputs (n : ℕ) (ω : Noise M.toSamplerData n) : TargetNoise M E n :=
  (P.encode ∘ ω.1, ω.2)

theorem measurePreserving_inputs (n : ℕ) :
    MeasurePreserving (P.inputs n) (runLaw M.toSamplerData n) (P.targetLaw n) :=
  P.measurePreserving_encode_runLaw n

/-- A fresh permutation selects the deleted label. The replacement uses
the survivor index and all attempts in the same event block. -/
def targetLive (n : ℕ) (ζ : TargetNoise M E n) : ℕ → Label n → E
  | 0 => ζ.1
  | k+1 =>
    let X := targetLive n ζ k
    let e := ζ.2 k
    let i := P.victim X e.1
    Function.update X i (P.eventBirth X e i)

/-- Event numbers start at one. The unused index zero agrees with index one,
as for the original birth function. -/
def targetBirth (n : ℕ) (ζ : TargetNoise M E n) (j : ℕ) : E :=
  let X := P.targetLive n ζ (j-1)
  let e := ζ.2 (j-1)
  P.eventBirth X e (P.victim X e.1)

theorem measurable_victim (n : ℕ) :
    Measurable (fun p : (Label n → E) × OrderCode n => P.victim p.1 p.2) := by
  classical
  apply measurable_from_prod_countable_left
  intro o
  let σ := decodeOrder n o
  let values (X : Label n → E) (i : Label n) := P.likelihood (X (σ i))
  let minimum (X : Label n → E) := Finset.univ.inf' Finset.univ_nonempty (values X)
  let ties (X : Label n → E) := Finset.univ.filter (fun i => values X i = minimum X)
  have hv (i : Label n) : Measurable (fun X => values X i) :=
    P.measurable_likelihood.comp (measurable_pi_apply _)
  have hmin : Measurable minimum :=
    (Continuous.finset_inf'_apply (s := Finset.univ) Finset.univ_nonempty
      (fun (i : Label n) _ => continuous_apply (A := fun _ : Label n => ℝ) i)).measurable.comp
      (Measurable.of_eval hv)
  have ht : Measurable ties := by
    apply measurable_finset_iff.mpr
    intro j
    simpa only [ties, Finset.mem_filter, Finset.mem_univ, true_and] using
      (measurableSet_setOfPred.mp (measurableSet_eq_fun (hv j) hmin))
  let first (s : Finset (Label n)) := if h : s.Nonempty then σ (s.min' h) else σ 0
  have hfirst : Measurable first := .of_discrete
  convert hfirst.comp ht using 1
  ext X
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (values X)
  have hne : (ties X).Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, he.symm⟩⟩
  simp only [Function.comp_apply, first, dite_eq_left hne]
  rfl

private theorem measurable_select {A : Type*} [MeasurableSpace A]
    {X : A → Label n → E} (hX : Measurable X) {i : A → Label n} (hi : Measurable i) :
    Measurable (fun a => X a (i a)) :=
  (measurable_from_prod_countable_left (f := fun p : (Label n → E) × Label n => p.1 p.2)
    measurable_pi_apply).comp (hX.prodMk hi)

theorem measurable_step {A : Type*} [MeasurableSpace A] (i : Fin M.T)
    {level : A → ℝ} {x : A → E} {e : A → Point d × ℝ}
    (hl : Measurable level) (hx : Measurable x) (he : Measurable e) :
    Measurable fun a => P.step i (level a) (x a) (e a) := by
  have hy : Measurable (fun a => P.draw i (x a) (e a)) :=
    (P.measurable_draw i).comp (hx.prodMk he)
  exact Measurable.ite (measurableSet_lt hl (P.measurable_likelihood.comp hy)) hy hx

theorem measurable_walk {A : Type*} [MeasurableSpace A]
    {level : A → ℝ} {x : A → E} {steps : A → Fin M.T → Point d × ℝ}
    (hl : Measurable level) (hx : Measurable x) (hs : Measurable steps) :
    Measurable fun a => P.walk (level a) (x a) (steps a) := by
  unfold walk
  induction List.finRange M.T generalizing x with
  | nil => exact hx
  | cons i js ih => exact ih (P.measurable_step i hl hx hs.eval)

theorem measurable_eventBirth {A : Type*} [MeasurableSpace A]
    {X : A → Label n → E} {e : A → EventNoise M.toSamplerData n} {i : A → Label n}
    (hX : Measurable X) (he : Measurable e) (hi : Measurable i) :
    Measurable fun a => P.eventBirth (X a) (e a) (i a) := by
  have hseed : Measurable (fun a => (i a).succAbove (e a).2.1) :=
    (Measurable.of_discrete (f := fun p : Label n × Fin (n+1) => p.1.succAbove p.2)).comp
      (hi.prodMk he.snd.fst)
  exact P.measurable_walk (P.measurable_likelihood.comp (measurable_select hX hi))
    (measurable_select hX hseed) he.snd.snd

theorem measurable_targetLive (n k : ℕ) : Measurable (fun ζ => P.targetLive n ζ k) := by
  induction k with
  | zero => exact measurable_fst
  | succ k ih =>
    let e := fun ζ : TargetNoise M E n => ζ.2 k
    let i := fun ζ => P.victim (P.targetLive n ζ k) (e ζ).1
    have he : Measurable e := measurable_snd.eval
    have hi : Measurable i := (P.measurable_victim n).comp (ih.prodMk he.fst)
    apply Measurable.of_eval
    intro j
    simp only [targetLive, Function.update_apply]
    exact Measurable.ite (measurableSet_eq_fun measurable_const hi)
      (P.measurable_eventBirth ih he hi) ih.eval

theorem measurable_targetBirth (n j : ℕ) : Measurable (fun ζ => P.targetBirth n ζ j) := by
  have hX := P.measurable_targetLive n (j-1)
  have he : Measurable (fun ζ : TargetNoise M E n => ζ.2 (j-1)) := measurable_snd.eval
  exact P.measurable_eventBirth hX he ((P.measurable_victim n).comp (hX.prodMk he.fst))

end Presentation
end ParticleReview.Conull
