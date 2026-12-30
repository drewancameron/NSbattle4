module

public import ParticleGatePrior

/-! # Independent redraws on every lifted seed

Simulate the smooth prior from fresh attempt noise alone, then encode
the result to obtain the target draw. The proposal law agrees on the
whole lifted state space, including exceptional rank fibers. This
allows uniform estimates over all seeds for filtered redraws. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Hard
open Menu

variable {d m : ℕ} {E : Type*} [MeasurableSpace E]

/-- The smooth proposal kernel is literally constant. Neither simulation
reads the current state. Only the rank identity requires a conull set. -/
theorem redraw_of_encoding (M : Model d) (π : Measure E) (z : E → ℝ)
    (hz : Measurable z) (f : Point d → E) (hf : Measurable f)
    (hp : M.prior.map f = π) (hr : ∀ᵐ x ∂M.prior, z (f x) = M.mass x) :
    ∃ D : Lift M π z (fun (_ : Unit) _ => Kernel.const E π),
      D.encode = f ∧ ∀ j, (D.schedule ()).kernel j = Kernel.const _ M.prior := by
  obtain ⟨g,hg,hl⟩ := Conull.attempt_draw M (Kernel.const Unit M.prior)
  have hm : Measurable (g ()) := hg.of_uncurry_left
  let S : RefreshSchedule M := {
    kernel := fun _ => Kernel.const _ M.prior
    markov := fun _ => by infer_instance
    draw := fun _ _ => g ()
    measurable_draw := fun _ => hm.comp measurable_snd
    law := fun _ _ => hl () }
  let P : Conull.Presentation S E := {
    encode := f
    measurable_encode := hf
    rank := z
    measurable_rank := hz
    rank_encode := hr
    draw := fun _ _ => f ∘ g ()
    measurable_draw := fun _ => (hf.comp hm).comp measurable_snd
    intertwine := fun _ => ae_of_all _ fun _ => ae_of_all _ fun _ => rfl }
  have hP : P.Realizes π z (fun _ => Kernel.const E π) := by
    refine ⟨hp,rfl,fun _ _ => ?_⟩
    exact (Measure.map_map hf hm).symm.trans (by rw [hl,Kernel.const_apply,hp,Kernel.const_apply])
  have hS : S.Reversible := by
    intro j A B hA hB
    simp only [S,Kernel.const_apply,setLIntegral_const,mul_comm]
  exact ⟨⟨f,hf,hp,hr,fun _ => S,fun _ => P,fun _ => rfl,fun _ => hP,fun _ => hS⟩,
    rfl,fun _ => rfl⟩

variable [StandardBorelSpace E] (π : Measure E) [IsProbabilityMeasure π] {L : E → ℝ}

/-- Any measurable uniform rank admits this pointwise lift. A one-element
menu has the joint measurability and common stable set instances. -/
theorem uniformLift {z : E → ℝ} (hz : Measurable z) (hu : π.map z = unitDraw)
    (ht : 0 < m) :
    ∃ D : Lift (Plateau.witness m ht) π z (Gate.base ht (fun _ => Kernel.const E π)),
      ∀ j x, ((D.schedule ()).kernel j x).map D.encode = π := by
  obtain ⟨f,hf,hp,hr⟩ := Conull.exists_encoding _ (Conull.plane_uniform ht) π z hz hu
  obtain ⟨D,_,hD⟩ := redraw_of_encoding _ π z hz f hf hp hr
  refine ⟨D,fun j x => ?_⟩
  rw [hD,Kernel.const_apply,D.map_prior]

/-- Atomless score law on the original target. -/
theorem atomlessLift (hL : Measurable L) [NullSingletonClass (π.map L)] (ht : 0 < m) :
    ∃ D : Lift (Plateau.witness m ht) π (RandomRank.scoreRank π L)
        (Gate.base ht (fun _ => Kernel.const E π)),
      ∀ j x, ((D.schedule ()).kernel j x).map D.encode = π :=
  uniformLift π (RandomRank.measurable_scoreRank π hL)
    (RandomRank.scoreRank_preserving π hL).map_eq ht

/-- Arbitrary score law with a fresh tie coordinate in every proposed pair. -/
theorem scoreLift (hL : Measurable L) (ht : 0 < m) :
    ∃ D : Lift (Plateau.witness m ht) (π.prod unitDraw) (RandomRank.rank π L)
        (Gate.base ht (fun _ => Kernel.const (E × ℝ) (π.prod unitDraw))),
      ∀ j x, ((D.schedule ()).kernel j x).map D.encode = π.prod unitDraw :=
  uniformLift (π.prod unitDraw) (RandomRank.measurable_rank π hL)
    (RandomRank.rank_preserving π hL).map_eq ht

end ParticleReview.Hard
