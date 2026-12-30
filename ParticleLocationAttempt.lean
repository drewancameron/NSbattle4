module

public import ParticleLocationTwo

/-! # The two attempts of the native location walk

The fit and rank cut stay fixed between attempts. Only the seed changes.
The first strict test determines that seed for the second independent
attempt, including when the draw fails the test or the walk holds. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Location
open CurvedRidge Menu

abbrev two := Plateau.witness 2 (by decide)

variable {n : ℕ} {τ : ℝ}
    (D : Lift two prior Hard.ridgeRank (fun p _ => full.kernel p))

theorem strict_step_law (p : Gate.Shape) (j : Fin 2) (w : ℝ) (x : ℝ × ℝ) :
    (two.toSamplerData.proposal.prod unitDraw).map ((D.presentation p).step j (1-w) x) =
      trial p w x := by
  have hl : (two.toSamplerData.proposal.prod unitDraw).map ((D.presentation p).draw j x) =
      full.kernel p x := D.draw_law p j x
  have ht : Measurable (fun y => if Hard.ridgeRank y < w then y else x) :=
    Measurable.ite (measurableSet_lt (RandomRank.measurable_scoreRank prior measurable_score)
      measurable_const) measurable_id measurable_const
  rw [trial,Hard.strictLaw,← hl,
    Measure.map_map ht ((D.presentation p).measurable_draw j).of_uncurry_left]
  congr 1
  funext e
  simp only [Function.comp_apply,Conull.Presentation.step,Conull.Presentation.likelihood,
    D.rank_eq,sub_lt_sub_iff_left]

theorem strict_walk_law (p : Gate.Shape) (w : ℝ) (x : ℝ × ℝ) :
    (Measure.pi fun _ : Fin 2 => two.toSamplerData.proposal.prod unitDraw).map
      ((D.presentation p).walk (1-w) x) = twoStep p w x := by
  let μ := two.toSamplerData.proposal.prod unitDraw
  let P := D.presentation p
  let g := P.step (0 : Fin 2) (1-w) x
  let G := fun t : (Point 2 × ℝ) × (Point 2 × ℝ) =>
    P.step (1 : Fin 2) (1-w) (g t.1) t.2
  have hg : Measurable g := P.measurable_step (0 : Fin 2)
    measurable_const measurable_const measurable_id
  have hG : Measurable G := P.measurable_step (1 : Fin 2)
    measurable_const (hg.comp measurable_fst) measurable_snd
  have he := measurePreserving_finTwoArrow μ
  have hmap : (Measure.pi fun _ : Fin 2 => μ).map (P.walk (1-w) x) = (μ.prod μ).map G :=
    (Measure.map_map hG he.measurable).symm.trans (congrArg (fun ν => ν.map G) he.map_eq)
  rw [hmap,twoStep,← strict_step_law D p 0 w x,Measure.bind_map hg.aemeasurable
    (measurable_trial p w).aemeasurable]
  have ht : Measurable (fun u => trial p w (g u)) := (measurable_trial p w).comp hg
  ext V hV
  rw [Measure.map_apply hG hV,Measure.prod_apply (hG hV),
    Measure.bind_apply hV ht.aemeasurable]
  apply lintegral_congr
  intro u
  have h : Measurable (P.step (1 : Fin 2) (1-w) (g u)) :=
    P.measurable_step (1 : Fin 2) measurable_const measurable_const measurable_id
  change _ = trial p w (g u) V
  rw [← strict_step_law D p 1 w (g u),Measure.map_apply h hV]
  rfl

/-- Freeze the surviving labels, random order and parent index before
integrating the exact pair of native attempt noises. -/
theorem event_birth_law (hτ : 0 < τ) (k : ℕ)
    (X : Label n → ℝ × ℝ) (o : OrderCode n) (i : Fin (n+1)) :
    let v := victimRank Hard.ridgeRank X o
    (Measure.pi fun _ : Fin 2 => two.toSamplerData.proposal.prod unitDraw).map
        (fun e => D.targetEventBirth (physicalBallFit hτ) k X (o,i,e)) =
      twoStep ((physicalBallFit hτ).c n k X o) (Hard.ridgeRank (X v)) (X (v.succAbove i)) := by
  intro v
  let p := (physicalBallFit hτ).c n k X o
  change (Measure.pi fun _ : Fin 2 => two.toSamplerData.proposal.prod unitDraw).map
    ((D.presentation p).walk (1-(D.presentation p).rank (X v)) (X (v.succAbove i))) = _
  rw [D.rank_eq]
  exact strict_walk_law D p _ _

def birthLaw (hτ : 0 < τ) (X : Label 1 → ℝ × ℝ) (o : OrderCode 1) (i : Fin 2) :
    Measure (ℝ × ℝ) :=
  (Measure.pi fun _ : Fin 2 => two.toSamplerData.proposal.prod unitDraw).map
    (fun e => D.targetEventBirth (physicalBallFit hτ) 0 X (o,i,e))

theorem birthLaw_eq (hτ : 0 < τ) (X : Label 1 → ℝ × ℝ) (o : OrderCode 1) (i : Fin 2) :
    let v := victimRank Hard.ridgeRank X o
    birthLaw D hτ X o i =
      twoStep ((physicalBallFit hτ).c 1 0 X o) (Hard.ridgeRank (X v)) (X (v.succAbove i)) :=
  event_birth_law D hτ 0 X o i

end ParticleReview.Location
