module

public import ParticleGateEnvelope
public import ParticleGateFamily
public import ParticleGateFeature
public import ParticleMenuAugment
public import ParticleMenuReports
public import ParticleMixDeadline

/-! # Stopped inference for symmetrically filtered physical proposals

A single realization of the base proposals works for every finite
parameter dimension and every jointly measurable symmetric acceptance
family satisfying the uniform Lipschitz bound. This precedes the choice
of fitting features, tolerances and reports. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview

variable {d r m : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]

namespace Menu.Lift
variable {π : Measure E} {z : E → ℝ} {K : Unit → Fin M.T → Kernel E E}
    (D : Lift M π z K) (G : Gate.FilterFamily E r)

theorem gate_step (p q : Fin r → Mix.Weight) (j : Fin M.T) (a : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (x : Point d) :
    |refreshStep M (((D.gated G).schedule p).kernel j) a f x -
      refreshStep M (((D.gated G).schedule q).kernel j) a f x| ≤
      2 * G.bound * dist p q := by
  let := (D.schedule ()).markov j
  exact Gate.step_lipschitz M (G.pull D.encode D.measurable_encode)
    ((D.schedule ()).kernel j) p q a hf hb x

instance gateFamily : (D.gated G).LipschitzFamily where
  W := Gate.family (D.gated G).schedule (D.gated G).reversible (2 * G.bound)
    (mul_pos two_pos G.pos) (D.gate_step G)
  schedule := rfl
  bound := 2 * G.bound * M.T
  pos := mul_pos (mul_pos two_pos G.pos) (Nat.cast_pos.mpr M.T_pos)
  close p q _ := Gate.family_close (D.gated G).schedule (D.gated G).reversible
    (2 * G.bound) (mul_pos two_pos G.pos) (D.gate_step G) p q
  envelope := D.gateEnvelope G
  measurable_draw := D.gate_measurable_draw G

/-- Each parameter dimension and filter uses this same base simulation. -/
def GateInference [IsProbabilityMeasure π] (L : E → ℝ) : Prop :=
  ∀ {r : ℕ} (G : Gate.FilterFamily E r), (D.gated G).VectorInference L

end Menu.Lift

namespace Gate
open Menu
variable [StandardBorelSpace E] (π : Measure E) [IsProbabilityMeasure π] {L : E → ℝ}

/-- With atoms, the base proposal first draws a new tie coordinate.
A gate rejection or a failed strict test retains the original pair.
A physical filter on E lifts by G.pull Prod.fst measurable_fst. -/
theorem scoreCLT (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y)
    (hb : ∃ B : ℝ, ∀ y, |L y| ≤ B) (ha : 0 < (π {y | 0 < L y}).toReal)
    (ht : 0 < m) (K : Fin m → Kernel E E) (hK : ∀ j, IsMarkovKernel (K j))
    (hrev : ∀ j, (K j).IsReversible π) :
    ∃ D : Lift (Plateau.witness m ht) (π.prod unitDraw) (RandomRank.rank π L)
      (fun _ : Unit => fun j => RandomRank.augment (K j)), D.GateInference (fun p => L p.1) := by
  obtain ⟨D⟩ := scoreLift π hL ht (fun _ : Unit => K) (fun _ => hK) (fun _ => hrev)
  obtain ⟨B,hb⟩ := hb
  refine ⟨D,fun {_} G => ?_⟩
  exact (D.gated G).vectorInference (hL.comp measurable_fst) (fun _ => h0 _) (B := B)
    (fun _ => hb _) ha measureReal_le_one (positive_rank_iff π hL h0)

/-- Regard a physical schedule as a one-entry menu on the witness model. -/
def base (ht : 0 < m) (K : Fin m → Kernel E E) (_ : Unit)
    (j : Fin (Plateau.witness m ht).T) : Kernel E E := K j

/-- For atomless scores the whole construction lives on the original target. -/
theorem atomlessCLT (hL : Measurable L) [NullSingletonClass (π.map L)]
    (h0 : ∀ y, 0 ≤ L y) (hb : ∃ B : ℝ, ∀ y, |L y| ≤ B)
    (ht : 0 < m) (K : Fin m → Kernel E E) (hK : ∀ j, IsMarkovKernel (K j))
    (hrev : ∀ j, (K j).IsReversible π) :
    ∃ D : Lift (Plateau.witness m ht) π (RandomRank.scoreRank π L) (base ht K),
      D.GateInference L := by
  obtain ⟨D⟩ := atomlessLift π hL ht (base ht K) (fun _ => hK) (fun _ => hrev)
  obtain ⟨B,hb⟩ := hb
  have hz : ∀ᵐ y ∂π, 0 < L y := by
    have hn : ∀ᵐ y ∂π.map L, y ≠ 0 := measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
    filter_upwards [ae_of_ae_map hL.aemeasurable hn] with y hy
    exact lt_of_le_of_ne (h0 y) (Ne.symm hy)
  have ha : 0 < (π {y | 0 < L y}).toReal := by
    rw [(mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const hL)).mp hz,ENNReal.toReal_one]
    exact zero_lt_one
  refine ⟨D,fun {_} G => ?_⟩
  exact (D.gated G).vectorInference hL h0 hb ha measureReal_le_one (positive_scoreRank_iff π hL h0)

end Gate
end ParticleReview
