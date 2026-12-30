module

public import ParticleSharedFlagHits
public import ParticleSharedSquareSampler
public import ParticleSharedStopped
public import ParticleSharedReadout

/-! # Stopped reports for random sections on a plateau and on a folded square -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Shared
attribute [local irreducible] Pool.pickIndex Pool.pick

namespace Flag
open Slice.Example

/-- A single coin per death selects full refresh or retention of the
parent's flag. Both direct algorithms have the exact row's report limits. -/
theorem growing (S : Draws D Q z unitDraw unitDraw) (moments : Bool)
    {ε : ℝ} (hε : 0 < ε) :
    Growing.Comparison moments prior (unitDraw.prod unitDraw)
      (fun n => unitDraw.prod (Pool.blockLaw unitDraw (powerPool moments ε n)))
      z score (exactDraw S.d S.G)
      (fun n => Pool.auxiliary (powerPool moments ε n) z S.d S.g) :=
  S.comparison joint (powerPool_conjugate hε) (fast_powerPool moments hε)
    measurable_score (fun x => by unfold score; split <;> norm_num) (inference S)

end Flag

namespace Square
open Pool.Square (rank measurable_rank)

def implementation : Draws D Q rank unitDraw prior :=
  ⟨draw, fresh, exact.choose, measurable_rank, measurable_draw, measurable_fresh,
    exact.choose_spec.1, draw_law, fresh_law, exact.choose_spec.2.1⟩

theorem implementation_pool (m : ℕ) :
    Pool.auxiliary m rank implementation.d implementation.g = pool m := rfl

/-- At cut one half the line sections have no positive essential lower
bound. Uniform stopped event comparison uses only the averaged quarter. -/
theorem stopped (moments : Bool) {ε δ b B : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {L : ℝ × ℝ → ℝ} (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hu : ∀ x, L x ≤ B)
    (hb : 0 < b) (hl : ∀ x, rank x < 1/2 → b ≤ L x) :
    implementation.Tracks moments prior (powerPool moments ε) L δ :=
  implementation.tracks (implementation.stopped joint (powerPool_conjugate hε)
    (fast_powerPool moments hε) hL h0 hu hb hl (by norm_num) average_half hδ)

theorem plateau (moments : Bool) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    implementation.Tracks moments prior (powerPool moments ε)
      (fun x => if rank x < 1/2 then 1 else 0) δ :=
  stopped moments hε hδ
    (Measurable.ite (measurableSet_lt measurable_rank measurable_const)
      measurable_const measurable_const)
    (fun x => by split <;> norm_num) (B := 1) (fun x => by split <;> norm_num)
    (b := 1) one_pos (fun x hx => by rw [ite_eq_left hx])

end Square
end ParticleReview.Shared
