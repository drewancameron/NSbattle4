module

public import ParticleLocationEvent
public import ParticleLocationPath
public import ParticleLocationRead
public import ParticleLocationDirect

/-! # The physical history for a predictably fitted location proposal

A history includes every labelled cloud, the fresh deletion order and
the surviving parent slot. The direct simulator can use a different
noise space. Its proposal law must agree at every seed and shape. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Location
open CurvedRidge Menu
variable {d : ℕ} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {M : Model d} {π : Measure E} [IsProbabilityMeasure π] {z : E → ℝ}
    {F : Family E π} {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem Simulation.projects (S : Simulation M z F) (p : Gate.Shape) (j : Fin M.T)
    (x : Point d) :
    ((S.lift.schedule p).kernel j x).map S.lift.encode = F.kernel p (S.lift.encode x) :=
  F.kernel_map S.he S.hp p x

abbrev DirectNoise (M : Model d) (E Ω : Type*) (n : ℕ) :=
  (Label n → E) × (ℕ → DirectEvent M Ω n)

def directLaw (M : Model d) (π : Measure E) (μ : Measure Ω) (n : ℕ) :
    Measure (DirectNoise M E Ω n) :=
  (Measure.pi fun _ : Label n => π).prod
    (Measure.infinitePi fun _ : ℕ => directEventLaw M μ n)

instance (n : ℕ) : IsProbabilityMeasure (directLaw M π μ n) := by
  unfold directLaw
  infer_instance

def directHistory (M : Model d) (z : E → ℝ) (f : Gate.Shape → E → Ω → E)
    (C : Selector E Gate.Shape) (n : ℕ) : DirectNoise M E Ω n → History E n :=
  path (directUpdate M z f C)

/-- A physical implementation is specified by its joint measurability
and one-attempt laws. Its draws can depend on the current seed. -/
structure Implements (F : Family E π) (μ : Measure Ω) (f : Gate.Shape → E → Ω → E) : Prop where
  measurable : Measurable (fun t : Gate.Shape × E × Ω => f t.1 t.2.1 t.2.2)
  law : ∀ p x, μ.map (f p x) = F.kernel p x

section
variable (D : Lift M π z (fun p _ => F.kernel p)) (C : Selector E Gate.Shape)
    {f : Gate.Shape → E → Ω → E}

theorem path_native (n : ℕ) :
    path (nativeUpdate (n := n) D C) = nativeHistory D C n := by
  funext ζ k
  have he : pathState (nativeUpdate D C) ζ k = D.targetLive C n ζ k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [pathState,nativeUpdate,ih,Lift.targetLive]
  simp only [path,nativeUpdate,nativeHistory,he]

omit [IsProbabilityMeasure μ] in
include D in
theorem measurable_directHistory (h : Implements F μ f) (n : ℕ) :
    Measurable (directHistory M z f C n) :=
  measurable_path (fun k => measurable_directUpdate D C n k h.measurable)

theorem history_law [D.Joint] (h : Implements F μ f) (n : ℕ) :
    IdentDistrib (nativeHistory D C n) (directHistory M z f C n)
      (targetLaw M π n) (directLaw M π μ n) := by
  refine ⟨(measurable_nativeHistory D C n).aemeasurable,
    (measurable_directHistory D C h n).aemeasurable,?_⟩
  rw [← path_native]
  exact path_law (Measure.pi fun _ : Label n => π) (eventLaw M.toSamplerData n)
    (directEventLaw M μ n) (measurable_nativeUpdate D C n)
    (fun k => measurable_directUpdate D C n k h.measurable)
    (fun k X => update_law D C k X h.measurable h.law)
end

variable {A : Set (ℝ × ℝ)} (o : Orientation) (hA : MeasurableSet A) (ha : 0 < prior.real A)

theorem Orientation.measurable_index : Measurable o.index := by
  cases o
  · exact measurable_id
  · exact continuous_adj.measurable

theorem Orientation.implements :
    letI := restricted_probability ha
    Implements (o.family hA ha) (volume[|disc]) (fun p => propose A (o.index p)) := by
  let := restricted_probability ha
  exact ⟨(measurable_joint_propose hA).comp
    ((o.measurable_index.comp measurable_fst).prodMk measurable_snd),o.law hA ha⟩

theorem Orientation.implements_pair :
    letI := restricted_probability ha
    Implements (o.family hA ha).carried ((volume[|disc]).prod unitDraw)
      (fun p => proposePair A (o.index p)) := by
  let := restricted_probability ha
  exact ⟨(measurable_joint_proposePair hA).comp
    ((o.measurable_index.comp measurable_fst).prodMk measurable_snd),o.carried_law hA ha⟩

end ParticleReview.Location
