module

public import ParticleIntrinsicRefresh
public import ParticleMixPrior
import all ParticleLocationWalk

/-! # Conditional law of an entire physical birth

After fixing the cloud, order and parent, the m independent inputs drive
the m-th power of the strict kernel. No assumption on the seed is needed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Intrinsic
open Menu Location

private theorem power_law {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {k : ℕ} (ρ : Measure Ω) [IsProbabilityMeasure ρ] (K : Kernel X X)
    {g : Fin k → X → Ω → X} (hg : ∀ j, Measurable (Function.uncurry (g j)))
    (h : ∀ j y, ρ.map (g j y) = K y) (x : X) :
    (Measure.pi fun _ : Fin k => ρ).map (run g x) = (K ^ k) x := by
  induction k generalizing x with
  | zero =>
    change (Measure.pi fun _ : Fin 0 => ρ).map (fun _ => x) = _
    rw [Measure.map_const,measure_univ,one_smul,pow_zero]
    rfl
  | succ k ih =>
    ext V hV
    rw [run_succ ρ g hg x hV,h, Nat.add_comm k 1, Kernel.pow_add_apply_eq_lintegral K 1 k x hV,
      pow_one]
    exact lintegral_congr fun y => congrArg (fun m : Measure X => m V)
      (ih (fun j => hg j.succ) (fun j => h j.succ) y)

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {z : ℝ → ℝ} {m n : ℕ} {hm : 0 < m}
    (D : Lift (Plateau.witness m hm) (μ.prod ν) (z ∘ Prod.fst) (branches μ ν m))

/-- The rank check is strict even if the proposed seed is at the level. -/
theorem step_law (hz : Measurable z) (p : Mix.Weight) (j : Fin m) (a : ℝ) (x : ℝ × Y) :
    ((Plateau.witness m hm).toSamplerData.proposal.prod unitDraw).map
      ((D.mixed.presentation p).step j (1-a) x) = accepted μ ν z a p x := by
  have h : ((Plateau.witness m hm).toSamplerData.proposal.prod unitDraw).map
      ((D.mixed.presentation p).draw j x) =
      Mix.kernel p (fun b => branches μ ν 1 b 0) x := D.mixed.draw_law p j x
  have ha : Measurable (fun y : ℝ × Y => if z y.1 < a then y else x) :=
    Measurable.ite (measurableSet_lt (hz.comp measurable_fst) measurable_const)
      measurable_id measurable_const
  rw [accepted_apply μ ν hz, ← h, Measure.map_map ha
    ((D.mixed.presentation p).measurable_draw j).of_uncurry_left]
  congr 1
  funext e
  simp only [Function.comp_apply, Conull.Presentation.step, Conull.Presentation.likelihood,
    D.mixed.rank_eq, sub_lt_sub_iff_left]

theorem walk_law (hz : Measurable z) (p : Mix.Weight) (a : ℝ) (x : ℝ × Y) :
    (Measure.pi fun _ : Fin m => (Plateau.witness m hm).toSamplerData.proposal.prod unitDraw).map
      ((D.mixed.presentation p).walk (1-a) x) = (accepted μ ν z a p ^ m) x := by
  let g := fun j => (D.mixed.presentation p).step j (1-a)
  have hg (j) : Measurable (Function.uncurry (g j)) :=
    (D.mixed.presentation p).measurable_step j measurable_const measurable_fst measurable_snd
  exact power_law _ _ hg (fun j => step_law D hz p j a) x

/-- Event k+1, after all survivor-dependent choices and before the attempt block. -/
theorem birth_law (hz : Measurable z) (C : Selector (ℝ × Y) Mix.Weight)
    (k : ℕ) (X : Label n → ℝ × Y) (o : OrderCode n) (i : Fin (n+1)) :
    let v := victimRank (z ∘ Prod.fst) X o
    let a := z (X v).1
    (Measure.pi fun _ : Fin m => (Plateau.witness m hm).toSamplerData.proposal.prod unitDraw).map
        (fun e => D.mixed.targetEventBirth C k X (o,i,e)) =
      (accepted μ ν z a (C.c n k X o) ^ m) (X (v.succAbove i)) := by
  intro v a
  simp only [Lift.targetEventBirth, Conull.Presentation.eventBirth, Conull.Presentation.likelihood,
    D.mixed.rank_eq]
  exact walk_law D hz _ a _

end ParticleReview.Intrinsic
