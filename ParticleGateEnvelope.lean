module

public import ParticleGateLift
public import ParticleGateStep
public import RefreshEnvelope
public import ParticleAdaptiveRecords
import RefreshApplications

/-! # Thinning costs no extra factor in the positive envelope

Both ways to reject lead to the same seed. For a nonnegative test the
filtered strict step is bounded by I + K, with K the unfiltered base
move. The ordered product therefore has multiplier 2^T. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview

variable {d r : ℕ} {M : Model d}

theorem Gate.step_le_base (R : Kernel (Point d) (Point d)) [IsMarkovKernel R]
    (p : Point d → Point d → Mix.Weight) (hp : Measurable (Function.uncurry p))
    (a : ℝ) {f g : Point d → ℝ} {B C : ℝ} (hf : Measurable f) (hn : 0 ≤ f)
    (hb : ∀ x, |f x| ≤ B) (hfg : f ≤ g) (hg : Measurable g) (hc : ∀ x, |g x| ≤ C) :
    refreshStep M (kernel R p hp) a f ≤ refreshStepEnvelope R g := by
  intro x
  have hi : Integrable g (R x) := .of_bound hg.aestronglyMeasurable C (ae_of_all _ hc)
  rw [refreshStep_eq M R p hp a hf hb x]
  calc
    _ ≤ ∫ y, g x + g y ∂R x := by
      refine integral_mono_of_nonneg (ae_of_all _ fun y => ?_)
        ((integrable_const _).add hi) (ae_of_all _ fun y => ?_)
      · dsimp only [Pi.zero_apply]
        split
        · linarith only [mul_nonneg (p x y).2.1 (hn y),
            mul_le_of_le_one_left (hn x) (p x y).2.2]
        · simpa using hn x
      · dsimp only
        split
        · linarith only [mul_le_of_le_one_left (hn y) (p x y).2.2,
            mul_nonneg (p x y).2.1 (hn x),hfg x,hfg y]
        · simpa using (hfg x).trans (le_add_of_nonneg_right ((hn y).trans (hfg y)))
    _ = _ := by rw [integral_add (integrable_const _) hi]; simp [refreshStepEnvelope]

namespace Menu.Lift
variable {E : Type*} [MeasurableSpace E] {π : Measure E} {z : E → ℝ}
    {K : Unit → Fin M.T → Kernel E E} (D : Lift M π z K) (G : Gate.Screen E r)

theorem gate_product_le (p : Fin r → Mix.Weight) (a : ℝ) {f : Point d → ℝ} {B : ℝ}
    (hf : Measurable f) (hn : 0 ≤ f) (hb : ∀ x, |f x| ≤ B) (l : List (Fin M.T)) :
    refreshProduct M (l.map (D.gateSchedule G p).kernel) a f ≤
      refreshEnvelope (l.map (D.schedule ()).kernel) f := by
  have hm (S : RefreshSchedule M) (js : List (Fin M.T)) :
      ∀ R ∈ js.map S.kernel, IsMarkovKernel R := by
    intro R h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact S.markov j
  induction l with
  | nil => exact le_rfl
  | cons j js ih =>
    have hl := hm (D.gateSchedule G p) js
    obtain ⟨hg,_,hc⟩ := refreshEnvelope_properties _ (hm (D.schedule ()) js) hf hn hb
    let := (D.schedule ()).markov j
    exact Gate.step_le_base ((D.schedule ()).kernel j) _
      ((G.pull D.encode D.measurable_encode).section_measurable p) a
      (measurable_refreshProduct M _ hl a hf) (refreshProduct_le_envelope M _ hl a hf hn hb).1
      (abs_refreshProduct_le M _ hl a hb) ih hg hc

def screenEnvelope (C : Selector E (Fin r → Mix.Weight)) (H : ℝ) :
    ((D.screened G).rule C).Envelope H where
  L := 2 ^ M.T
  one_le := one_le_pow₀ (by norm_num)
  op := refreshEnvelope (D.schedule ()).moves
  properties := by
    intro f B hf hn hb
    have hp := refreshEnvelope_properties _ (D.schedule ()).markov_moves hf hn hb
    have hi := integral_refreshEnvelope M _ (D.schedule ()).markov_moves
      ((D.schedule ()).invariant_moves (D.reversible ())) hf hn hb
    rw [(D.schedule ()).length_moves] at hp hi
    exact ⟨hp.1,hp.2.1,hp.2.2,hi.le⟩
  dominates := by
    intro n k _ X o q f B hf hn hb
    rw [RefreshSchedule.moves,RefreshSchedule.moves,List.ofFn_eq_map,List.ofFn_eq_map]
    exact D.gate_product_le G (C.c n k (D.encode ∘ X) o) q hf hn hb _

abbrev gateEnvelope (F : Gate.FilterFamily E r) := D.screenEnvelope F.toScreen

end Menu.Lift
end ParticleReview
