module

public import ParticleSliceLift
public import ParticleGatePrior
import RefreshApplications

/-! # Uniform control for a vector of stage probabilities

Each stage is dominated by the identity plus its corresponding base
kernel. The same product envelope works for every choice of the vector.
The variation bound adds the per-stage errors in the sup metric. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Menu.Lift
open Slice
variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {π : Measure E} {z : E → ℝ} {K : Unit → Fin M.T → Kernel E E}
    (D : Lift M π z K)

theorem staged_product_le (p : Fin M.T → Mix.Weight) (a : ℝ) {f : Point d → ℝ} {B : ℝ}
    (hf : Measurable f) (hn : 0 ≤ f) (hb : ∀ x, |f x| ≤ B) (l : List (Fin M.T)) :
    refreshProduct M (l.map (D.stagedSchedule p).kernel) a f ≤
      refreshEnvelope (l.map (D.schedule ()).kernel) f := by
  have hm (S : RefreshSchedule M) (js : List (Fin M.T)) :
      ∀ R ∈ js.map S.kernel, IsMarkovKernel R := by
    intro R h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact S.markov j
  induction l with
  | nil => exact le_rfl
  | cons j js ih =>
    have hl := hm (D.stagedSchedule p) js
    obtain ⟨hg,_,hc⟩ := refreshEnvelope_properties _ (hm (D.schedule ()) js) hf hn hb
    let := (D.schedule ()).markov j
    exact Gate.step_le_base ((D.schedule ()).kernel j) (fun _ _ => p j)
      measurable_const a (measurable_refreshProduct M _ hl a hf)
      (refreshProduct_le_envelope M _ hl a hf hn hb).1
      (abs_refreshProduct_le M _ hl a hb) ih hg hc

def stagedEnvelope (C : Selector E (Fin M.T → Mix.Weight)) (H : ℝ) :
    (D.staged.rule C).Envelope H where
  L := 2 ^ M.T
  one_le := one_le_pow₀ (by norm_num)
  op := refreshEnvelope (D.schedule ()).moves
  properties := (D.gateEnvelope (stageGate E ⟨0,M.T_pos⟩) C H).properties
  dominates := by
    intro n k _ X o q f B hf hn hb
    rw [RefreshSchedule.moves,RefreshSchedule.moves,List.ofFn_eq_map,List.ofFn_eq_map]
    exact D.staged_product_le (C.c n k (D.encode ∘ X) o) q hf hn hb _

theorem staged_step (p q : Fin M.T → Mix.Weight) (j : Fin M.T) (a : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (x : Point d) :
    |refreshStep M ((D.staged.schedule p).kernel j) a f x -
      refreshStep M ((D.staged.schedule q).kernel j) a f x| ≤ 2 * dist p q := by
  have h := D.gate_step (stageGate E j) p q j a hf hb x
  rw [show (stageGate E j).bound = 1 from rfl,mul_one] at h
  exact h

instance stagedFamily : D.staged.LipschitzFamily where
  W := Gate.family D.staged.schedule D.staged.reversible 2 two_pos D.staged_step
  schedule := rfl
  bound := 2 * M.T
  pos := mul_pos two_pos (Nat.cast_pos.mpr M.T_pos)
  close p q _ := Gate.family_close D.staged.schedule D.staged.reversible 2 two_pos D.staged_step p q
  envelope := D.stagedEnvelope
  measurable_draw := D.staged_measurable_draw

end ParticleReview.Menu.Lift
