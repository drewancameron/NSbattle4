module

public import ParticleSliceStage
public import ParticleSliceFamily
import all ParticlePoolWalk
import all ParticleLocationWalk

/-! # The ordered strict walk realizes the list of stages

Splitting off the first independent block gives the head stage applied
to the expected mark of the remaining stages. The test is strict at each
step, including when the initial seed is on the boundary. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Slice
open Location
variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {π : Measure X} {z f : X → ℝ} {B : ℝ}

def base (l : List (Stage π)) (_ : Unit) (j : Fin l.length) : Kernel X X := (l.get j).K

def probs (l : List (Stage π)) (a : ℝ) (j : Fin l.length) : Mix.Weight := (l.get j).prob a

theorem continuous_probs (l : List (Stage π)) : Continuous (probs l) :=
  continuous_pi fun j => (l.get j).continuous

private theorem run_applyList (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hz : Measurable z) (a : ℝ) (l : List (Stage π)) (x : X)
    (hf : Measurable f) (hb : ∀ y, |f y| ≤ B)
    {g : Fin l.length → X → Ω → X} (hg : ∀ i, Measurable (Function.uncurry (g i)))
    (hl : ∀ i y, μ.map (g i y) =
      ((l.get i).move a y).map (fun t => if z t < a then t else y)) :
    (∫ e, f (run g x e) ∂Measure.pi fun _ => μ) = applyList z a l f x := by
  induction l generalizing x with
  | nil => simp [run,applyList]
  | cons s l ih =>
    have htail (y : X) :
        (∫ e, f (run (fun i : Fin l.length => g i.succ) y e) ∂Measure.pi fun _ => μ) =
          applyList z a l f y :=
      ih y (fun i => hg i.succ) (fun i => hl i.succ)
    have ha : Measurable (fun t => if z t < a then t else x) :=
      Measurable.ite (measurableSet_lt hz measurable_const) measurable_id measurable_const
    have hm := (properties hz a l hf hb).1.aestronglyMeasurable
      (μ := μ.map (g 0 x))
    refine (Pool.run_integral (n := l.length) μ hg hf hb x).trans ?_
    simp_rw [htail]
    rw [← integral_map (φ := g 0 x) (hg 0).of_uncurry_left.aemeasurable hm,hl,
      integral_map ha.aemeasurable (properties hz a l hf hb).1.aestronglyMeasurable]
    rfl

theorem walk_applyList {l : List (Stage π)} {hl : 0 < l.length}
    (D : Menu.Lift (Plateau.witness l.length hl) π z (base l))
    (a : ℝ) (x : X) (hf : Measurable f) (hb : ∀ y, |f y| ≤ B) :
    (∫ y, f y ∂(Measure.pi fun _ : Fin l.length =>
      (Plateau.witness l.length hl).toSamplerData.proposal.prod unitDraw).map
        ((D.staged.presentation (probs l a)).walk (1-a) x)) = applyList z a l f x := by
  let μ := (Plateau.witness l.length hl).toSamplerData.proposal.prod unitDraw
  let P := D.staged.presentation (probs l a)
  let g := fun j => P.step j (1-a)
  have hg (j) : Measurable (Function.uncurry (g j)) :=
    P.measurable_step j measurable_const measurable_fst measurable_snd
  have hw : Measurable (run g x) := (measurable_run hg).of_uncurry_left
  change (∫ y, f y ∂(Measure.pi fun _ => μ).map (run g x)) = _
  rw [integral_map hw.aemeasurable hf.aestronglyMeasurable]
  refine run_applyList μ D.base_rank a l x hf hb hg ?_
  intro i y
  let accept := fun t => if z t < a then t else y
  have ha : Measurable accept :=
    Measurable.ite (measurableSet_lt D.base_rank measurable_const) measurable_id measurable_const
  have he : g i y = accept ∘ P.draw i y := by
    funext u
    simp only [g,P,Conull.Presentation.step,Conull.Presentation.likelihood,
      sub_lt_sub_iff_left,Function.comp_apply,accept]
    rfl
  rw [he,← Measure.map_map ha (P.measurable_draw i).of_uncurry_left]
  exact congrArg (Measure.map accept) (D.staged.draw_law (probs l a) i y)

end ParticleReview.Slice
