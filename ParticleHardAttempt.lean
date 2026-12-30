module

public import ParticleHardSquare
public import ParticleHardCut

/-! # Strict trials on the square

A failed rank test returns the seed, including when it is on the deleted
level. The map identities hold at every seed. For a one-attempt walk we
fix the live cloud, the fresh order and the surviving parent index, and
integrate over the remaining independent attempt block. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Hard
open CurvedRidge Menu

def strictLaw (z : ℝ × ℝ → ℝ) (w : ℝ) (a : ℝ × ℝ) (μ : Measure (ℝ × ℝ)) :
    Measure (ℝ × ℝ) :=
  μ.map (fun y => if z y < w then y else a)

variable {z : ℝ × ℝ → ℝ} {w : ℝ} {a : ℝ × ℝ} {μ : Measure (ℝ × ℝ)}

private theorem measurable_strict (hz : Measurable z) (w : ℝ) (a : ℝ × ℝ) :
    Measurable (fun y => if z y < w then y else a) :=
  Measurable.ite (measurableSet_lt hz measurable_const) measurable_id measurable_const

theorem strictLaw_apply {V : Set (ℝ × ℝ)} (hz : Measurable z) (hV : MeasurableSet V)
    (ha : a ∉ V) :
    strictLaw z w a μ V = μ (V ∩ {y | z y < w}) := by
  rw [strictLaw,Measure.map_apply (measurable_strict hz w a) hV]
  congr 1
  ext y
  by_cases hy : z y < w <;> simp [hy,ha]

variable {m n : ℕ} {τ : ℝ}

/-- One actual screened draw and the strict level comparison, for any
attempt in the schedule. The likelihood level is one minus the rank. -/
theorem strict_step_law {hm : 0 < m}
    (D : Lift (Plateau.witness m hm) prior (RandomRank.scoreRank prior score)
      (Gate.base hm (ballBase m))) (p : Gate.Shape) (j : Fin m) (w : ℝ) (a : ℝ × ℝ) :
    ((Plateau.witness m hm).toSamplerData.proposal.prod unitDraw).map
      (((D.screened ellipsoid).presentation p).step j (1-w) a) =
      strictLaw (RandomRank.scoreRank prior score) w a (move p a) := by
  have hl : ((Plateau.witness m hm).toSamplerData.proposal.prod unitDraw).map
      (((D.screened ellipsoid).presentation p).draw j a) = move p a :=
    (D.screened ellipsoid).draw_law p j a
  rw [strictLaw,← hl,Measure.map_map
    (measurable_strict (RandomRank.measurable_scoreRank prior measurable_score) w a)
    (((D.screened ellipsoid).presentation p).measurable_draw j).of_uncurry_left]
  congr 1
  funext e
  simp only [Function.comp_apply,Conull.Presentation.step,Conull.Presentation.likelihood,
    (D.screened ellipsoid).rank_eq,sub_lt_sub_iff_left]

/-- All fitting and deletion choices are held fixed. Only the proposal
and uniform entry of the one-attempt event are drawn here. -/
theorem event_birth_law
    (D : Lift (Plateau.witness 1 zero_lt_one) prior (RandomRank.scoreRank prior score)
      (Gate.base zero_lt_one (ballBase 1))) (hτ : 0 < τ) (k : ℕ)
    (X : Label n → ℝ × ℝ) (o : OrderCode n) (i : Fin (n+1)) :
    let z := RandomRank.scoreRank prior score
    let v := victimRank z X o
    let a := X (v.succAbove i)
    (Measure.pi fun _ : Fin 1 =>
      (Plateau.witness 1 zero_lt_one).toSamplerData.proposal.prod unitDraw).map
        (fun e => (D.screened ellipsoid).targetEventBirth (physicalBallFit hτ) k X (o,i,e)) =
      strictLaw z (z (X v)) a (move ((physicalBallFit hτ).c n k X o) a) := by
  intro z v a
  let p := (physicalBallFit hτ).c n k X o
  let P := (D.screened ellipsoid).presentation p
  have hm : Measurable (P.step (0 : Fin 1) (1-z (X v)) a) :=
    P.measurable_step (0 : Fin 1) measurable_const measurable_const measurable_id
  have he := measurePreserving_eval (fun _ : Fin 1 =>
    (Plateau.witness 1 zero_lt_one).toSamplerData.proposal.prod unitDraw) 0
  exact (Measure.map_map hm he.measurable).symm.trans
    ((congrArg (fun ν => ν.map (P.step (0 : Fin 1) (1-z (X v)) a)) he.map_eq).trans
      (strict_step_law D p 0 (z (X v)) a))

end ParticleReview.Hard
