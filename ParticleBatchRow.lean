module

public import ParticleBatchSelection

/-! # The two-death product row

A single order is revealed before either seed. Both draws use the pre-batch
cloud. Each label drawn as a seed remains available to the other draw. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Batch
variable {d n : ℕ} (M : Model d)

abbrev Block (n : ℕ) := Fin (n+1) × (Fin M.T → Point d × ℝ)

abbrev Event (n : ℕ) := OrderCode (n+1) × Block M n × Block M n

abbrev Noise (n : ℕ) := (Label (n+1) → Point d) × (ℕ → Event M n)

abbrev blockLaw (n : ℕ) : Measure (Block M n) :=
  (uniformFinite (Fin (n+1))).prod
    (Measure.pi fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw)

def eventLaw (n : ℕ) : Measure (Event M n) :=
  (uniformFinite (OrderCode (n+1))).prod ((blockLaw M n).prod (blockLaw M n))

instance (n : ℕ) : IsProbabilityMeasure (eventLaw M n) := by
  unfold eventLaw
  infer_instance

def runLaw (n : ℕ) : Measure (Noise M n) :=
  (Measure.pi fun _ : Label (n+1) => M.toSamplerData.prior).prod
    (Measure.infinitePi fun _ : ℕ => eventLaw M n)

instance (n : ℕ) : IsProbabilityMeasure (runLaw M n) := by
  unfold runLaw
  infer_instance

variable {M} (S : RefreshSchedule M)

def draw (X : Label (n+1) → Point d) (o : OrderCode (n+1)) (u : Block M n) :=
  S.eventBirth (reduced M X o) (orderId n,u) (index M X o)

theorem draw_eq (X : Label (n+1) → Point d) (o : OrderCode (n+1)) (u : Block M n) :
    draw S X o u = S.walk (cut M X o) (X (survivor M X o u.1)) u.2 := rfl

theorem measurable_draw (n : ℕ) :
    Measurable (fun p : ((Label (n+1) → Point d) × OrderCode (n+1)) × Block M n =>
      draw S p.1.1 p.1.2 p.2) := by
  have hr : Measurable (fun p : ((Label (n+1) → Point d) × OrderCode (n+1)) × Block M n =>
      reduced M p.1.1 p.1.2) := (measurable_reduced M n).comp measurable_fst
  exact S.measurable_eventBirth hr (measurable_const.prodMk measurable_snd)
    ((measurable_victim M.toSamplerData n).comp (hr.prodMk measurable_const))

def pair (X : Label (n+1) → Point d) (e : Event M n) :=
  (draw S X e.1 e.2.1,draw S X e.1 e.2.2)

def live (n : ℕ) (ω : Noise M n) : ℕ → Label (n+1) → Point d
  | 0 => ω.1
  | k+1 =>
    let X := live n ω k
    let e := ω.2 k
    let y := pair S X e
    Function.update (Function.update X (first M X e.1) y.1) (second M X e.1) y.2

/-- Birth and deletion pairs are indexed from one. The unused index
zero repeats batch one because subtraction on natural numbers truncates. -/
def birth (n : ℕ) (ω : Noise M n) (j : ℕ) :=
  pair S (live S n ω (j-1)) (ω.2 (j-1))

def deleted (n : ℕ) (ω : Noise M n) (j : ℕ) :=
  let X := live S n ω (j-1)
  let o := (ω.2 (j-1)).1
  (X (first M X o),X (second M X o))

private theorem measurable_twice {A X O U Y : Type*}
    [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace O] [MeasurableSpace U]
    [MeasurableSpace Y] (f : X → O → U → Y)
    (hf : Measurable (fun p : (X × O) × U => f p.1.1 p.1.2 p.2))
    {x : A → X} {e : A → O × U × U} (hx : Measurable x) (he : Measurable e) :
    Measurable (fun a => (f (x a) (e a).1 (e a).2.1, f (x a) (e a).1 (e a).2.2)) :=
  (hf.comp ((hx.prodMk he.fst).prodMk he.snd.fst)).prodMk
    (hf.comp ((hx.prodMk he.fst).prodMk he.snd.snd))

theorem measurable_pair {A : Type*} [MeasurableSpace A]
    {X : A → Label (n+1) → Point d} {e : A → Event M n}
    (hx : Measurable X) (he : Measurable e) :
    Measurable (fun a => pair S (X a) (e a)) :=
  measurable_twice (draw S (n := n)) (measurable_draw S n) hx he

theorem measurable_live (n k : ℕ) : Measurable (fun ω => live S n ω k) := by
  induction k with
  | zero => exact measurable_fst
  | succ k ih =>
    have he : Measurable (fun ω : Noise M n => ω.2 k) := measurable_snd.eval
    have h₁ := (measurable_first M n).comp (ih.prodMk he.fst)
    have h₂ := (measurable_second M n).comp (ih.prodMk he.fst)
    have hy := measurable_pair S ih he
    apply Measurable.of_eval
    intro i
    simp only [live,Function.update_apply]
    exact Measurable.ite (measurableSet_eq_fun measurable_const h₂) hy.snd
      (Measurable.ite (measurableSet_eq_fun measurable_const h₁) hy.fst ih.eval)

theorem measurable_birth (n j : ℕ) : Measurable (fun ω => birth S n ω j) :=
  measurable_pair S (measurable_live S n (j-1)) ((measurable_pi_apply (j-1)).comp measurable_snd)

end ParticleReview.Batch
