module

public import ParticleLocationSimulation
public import ParticleLocationBalance
public import ParticleLocationEnvelope
public import ParticleMixMeasurable

/-! # Simultaneous lift of a family of symmetric jump densities

The simulator is chosen once for the whole shape cube. Its two
decodings use the same random input and agree at every auxiliary
point. A single conull set suffices for all rank identities. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Location
open Menu

structure Simulation {d : ℕ} (M : Model d) {E : Type*} [MeasurableSpace E]
    {π : Measure E} (z : E → ℝ) (F : Family E π) where
  e : Point d → E
  he : Measurable e
  hp : M.prior.map e = π
  hz : Measurable z
  hr : ∀ᵐ x ∂M.prior, z (e x) = M.mass x
  g : Gate.Shape × E → Point d × ℝ → ℝ × Point d
  hg : Measurable (Function.uncurry g)
  law : ∀ s, (M.toSamplerData.proposal.prod unitDraw).map (g s) = F.ticket M e s.1 s.2

namespace Simulation
variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {π : Measure E} {z : E → ℝ} {F : Family E π} (S : Simulation M z F)

def smooth (p : Gate.Shape) (x : Point d) (w : Point d × ℝ) : Point d :=
  read id x (S.g (p,S.e x) w)

def target (p : Gate.Shape) (x : E) (w : Point d × ℝ) : E :=
  read S.e x (S.g (p,x) w)

theorem smooth_measurable :
    Measurable (fun q : Gate.Shape × Point d × Point d × ℝ => S.smooth q.1 q.2.1 q.2.2) :=
  measurable_read measurable_id measurable_snd.fst (S.hg.comp
    ((measurable_fst.prodMk (S.he.comp measurable_snd.fst)).prodMk measurable_snd.snd))

theorem target_measurable :
    Measurable (fun q : Gate.Shape × E × Point d × ℝ => S.target q.1 q.2.1 q.2.2) :=
  measurable_read S.he measurable_snd.fst (S.hg.comp
    ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd))

theorem commute (p : Gate.Shape) (x : Point d) (w : Point d × ℝ) :
    S.target p (S.e x) w = S.e (S.smooth p x w) :=
  read_commute _ _ _

def schedule (p : Gate.Shape) : RefreshSchedule M where
  kernel _ := (F.pull S.e S.he S.hp).kernel p
  markov _ := by infer_instance
  draw _ := S.smooth p
  measurable_draw _ := S.smooth_measurable.comp (measurable_const.prodMk measurable_id)
  law _ x := by
    change (M.toSamplerData.proposal.prod unitDraw).map (read id x ∘ S.g (p,S.e x)) = _
    rw [← Measure.map_map (show Measurable (read id x) from
      measurable_read measurable_id measurable_const measurable_id) S.hg.of_uncurry_left,S.law]
    exact F.ticket_smooth S.he S.hp p x

def presentation (p : Gate.Shape) : Conull.Presentation (S.schedule p) E where
  encode := S.e
  measurable_encode := S.he
  rank := z
  measurable_rank := S.hz
  rank_encode := S.hr
  draw _ := S.target p
  measurable_draw _ := S.target_measurable.comp (measurable_const.prodMk measurable_id)
  intertwine _ := ae_of_all _ fun x => ae_of_all _ fun w => S.commute p x w

variable [IsProbabilityMeasure π]

def lift : Lift M π z (fun p _ => F.kernel p) where
  encode := S.e
  measurable_encode := S.he
  map_prior := S.hp
  rank_encode := S.hr
  schedule := S.schedule
  presentation := S.presentation
  encode_eq _ := rfl
  realizes p := by
    refine ⟨S.hp,rfl,fun j x => ?_⟩
    change (M.toSamplerData.proposal.prod unitDraw).map (read S.e x ∘ S.g (p,x)) = _
    rw [← Measure.map_map (show Measurable (read S.e x) from
      measurable_read S.he measurable_const measurable_id) S.hg.of_uncurry_left,S.law]
    exact F.ticket_target S.he S.hp p x
  reversible p _ := (F.pull S.e S.he S.hp).reversible p

instance joint : S.lift.Joint where
  smooth n := Mix.measurable_birth
    (Ω := Gate.Shape × (Label n → Point d) × EventNoise M.toSamplerData n × Label n)
    (n := n) (p := Prod.fst) S.lift.schedule (fun _ => S.smooth_measurable)
    measurable_fst measurable_snd.fst measurable_snd.snd.fst measurable_snd.snd.snd
  target n := Mix.measurable_targetBirth
    (Ω := Gate.Shape × (Label n → E) × EventNoise M.toSamplerData n × Label n)
    (n := n) (p := Prod.fst) S.lift.presentation S.hz S.lift.rank_eq
    (fun _ => S.target_measurable)
    measurable_fst measurable_snd.fst measurable_snd.snd.fst measurable_snd.snd.snd

instance controls : S.lift.LipschitzFamily :=
  family_control S.lift (F.pull S.e S.he S.hp) (fun _ _ => rfl) (fun _ => S.smooth_measurable)

instance stable : S.lift.Stable where
  common {u} hu := by
    obtain ⟨B,hsub,hB,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp (hu.and S.hr))
    have hg (x) (hx : x ∈ Bᶜ) : u x ∧ z (S.e x) = M.mass x :=
      of_not_not fun h => hx (hsub h)
    refine ⟨Bᶜ,hB.compl,?_,hg,?_⟩
    · rw [ae_iff]
      simpa using hnull
    intro p x hx
    refine ⟨(hg x hx).2,fun j => ?_⟩
    have hke : ∀ᵐ y ∂(S.schedule p).kernel j x, y ∈ Bᶜ := by
      have hb := (F.pull S.e S.he S.hp).kernel_le p x B
      rw [Measure.add_apply,Measure.smul_apply,hnull,smul_zero,
        Measure.dirac_apply' _ hB,indicator_of_notMem hx,zero_add] at hb
      rw [ae_iff]
      simpa [schedule] using (nonpos_iff_eq_zero.mp hb)
    rw [← (S.schedule p).law j x] at hke
    exact (ae_of_ae_map ((S.schedule p).measurable_draw j).of_uncurry_left.aemeasurable hke).mono
      fun w hw => ⟨hw,S.commute p x w⟩

end Simulation
end ParticleReview.Location
