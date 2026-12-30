module

public import ParticleGateLift

/-! # A separate gate probability at each attempted move

The vector is selected before the parent. Stage j uses component j and
its own independent proposal block, with the same encoding and rank at
all stages. Rejection keeps the full state, including any tie coordinate. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview

def Slice.stageGate (E : Type*) [MeasurableSpace E] {r : ℕ} (j : Fin r) :
    Gate.FilterFamily E r where
  prob p _ _ := p j
  measurable := (measurable_pi_apply j).comp measurable_fst
  symm _ _ _ := rfl
  bound := 1
  pos := zero_lt_one
  lip p q _ _ := by
    rw [one_mul,← Real.dist_eq]
    exact dist_le_pi_dist p q j

namespace Menu.Lift
open Slice
variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {π : Measure E} {z : E → ℝ} {K : Unit → Fin M.T → Kernel E E}
    (D : Lift M π z K)

def stagedSchedule (p : Fin M.T → Mix.Weight) : RefreshSchedule M where
  kernel j := ((D.gated (stageGate E j)).schedule p).kernel j
  markov j := ((D.gated (stageGate E j)).schedule p).markov j
  draw j := ((D.gated (stageGate E j)).schedule p).draw j
  measurable_draw j := ((D.gated (stageGate E j)).schedule p).measurable_draw j
  law j := ((D.gated (stageGate E j)).schedule p).law j

def stagedPresentation (p : Fin M.T → Mix.Weight) :
    Conull.Presentation (D.stagedSchedule p) E where
  encode := D.encode
  measurable_encode := D.measurable_encode
  rank := z
  measurable_rank := D.base_rank
  rank_encode := D.rank_encode
  draw j := ((D.gated (stageGate E j)).presentation p).draw j
  measurable_draw j := ((D.gated (stageGate E j)).presentation p).measurable_draw j
  intertwine j := ((D.gated (stageGate E j)).presentation p).intertwine j

def stagedKernel (p : Fin M.T → Mix.Weight) (j : Fin M.T) : Kernel E E :=
  D.gateKernel (stageGate E j) p j

theorem stagedKernel_eq (p : Fin M.T → Mix.Weight) (j : Fin M.T) :
    D.stagedKernel p j =
      @Gate.kernel _ _ (K () j) (D.base_markov j) (fun _ _ => p j) measurable_const := rfl

def staged : Lift M π z D.stagedKernel where
  encode := D.encode
  measurable_encode := D.measurable_encode
  map_prior := D.map_prior
  rank_encode := D.rank_encode
  schedule := D.stagedSchedule
  presentation := D.stagedPresentation
  encode_eq _ := rfl
  realizes p := ⟨D.map_prior,rfl,fun j => (D.gated (stageGate E j)).draw_law p j⟩
  reversible p j := (D.gated (stageGate E j)).reversible p j

theorem staged_measurable_draw (j : Fin M.T) :
    Measurable (fun q : (Fin M.T → Mix.Weight) × Point d × Point d × ℝ =>
      (D.staged.schedule q.1).draw j q.2.1 q.2.2) :=
  D.gate_measurable_draw (stageGate E j) j

instance stagedJoint : D.staged.Joint where
  smooth n := Mix.measurable_birth
    (Ω := (Fin M.T → Mix.Weight) × (Label n → Point d) × EventNoise M.toSamplerData n × Label n)
    (n := n) (p := Prod.fst) D.staged.schedule D.staged_measurable_draw
    measurable_fst measurable_snd.fst measurable_snd.snd.fst measurable_snd.snd.snd
  target n := Mix.measurable_targetBirth
    (Ω := (Fin M.T → Mix.Weight) × (Label n → E) × EventNoise M.toSamplerData n × Label n)
    (n := n) (p := Prod.fst) D.staged.presentation D.base_rank D.staged.rank_eq
    (fun j => D.gate_measurable_target (stageGate E j).toScreen j)
    measurable_fst measurable_snd.fst measurable_snd.snd.fst measurable_snd.snd.snd

instance stagedStable : D.staged.Stable where
  common hp := by
    obtain ⟨A,hm,ha,hg,h⟩ := D.exists_stable hp
    refine ⟨A,hm,ha,hg,fun p x hx => ⟨(hg x hx).2,fun j => ?_⟩⟩
    have hbase := (h () x hx).2 j
    rw [D.encode_eq] at hbase
    exact (D.gate_coupling (stageGate E j).toScreen hx j hbase).mono fun _ hw => hw p

end Menu.Lift
end ParticleReview
