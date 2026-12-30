module

public import ParticleGateDraw
public import ParticleGateBalance
public import ParticleMixMeasurable
public import ParticleMenuCoupling

/-! # A single representation of the filtered physical walk

The only base schedule is indexed by Unit. Its proposal is drawn once
per attempt. The auxiliary states use the very same uniform and test
the physical endpoints. In particular, gate rejection on a space of
pairs keeps the old pair, including its carried rank coordinate. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Menu.Lift
open Gate

variable {d r : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {π : Measure E} {z : E → ℝ} {K : Unit → Fin M.T → Kernel E E}
    (D : Lift M π z K) (G : Screen E r)

include D in
theorem base_markov (j : Fin M.T) : IsMarkovKernel (K () j) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [← D.draw_law () j x,Measure.map_apply
    ((D.presentation ()).measurable_draw j).of_uncurry_left MeasurableSet.univ,
    Set.preimage_univ,measure_univ]

include D in
theorem base_rank : Measurable z := by
  rw [← D.rank_eq ()]
  exact (D.presentation ()).measurable_rank

def gateSchedule (p : Fin r → Mix.Weight) : RefreshSchedule M where
  kernel j := @Gate.kernel _ _ ((D.schedule ()).kernel j) ((D.schedule ()).markov j)
    ((G.pull D.encode D.measurable_encode).prob p)
    ((G.pull D.encode D.measurable_encode).section_measurable p)
  markov j := by let := (D.schedule ()).markov j; exact Gate.markov _ _ _
  draw j x := Gate.draw M (G.pull D.encode D.measurable_encode) p x ((D.schedule ()).draw j x)
  measurable_draw j := Gate.measurable_draw M _ (measurable_const (a := p)) measurable_fst
    ((D.schedule ()).measurable_draw j) measurable_snd
  law j x := by
    let := (D.schedule ()).markov j
    exact Gate.draw_law M _ p _ x _ ((D.schedule ()).measurable_draw j).of_uncurry_left
      ((D.schedule ()).law j x)

theorem gate_coupling {A : Set (Point d)} {x : Point d} (hx : x ∈ A) (j : Fin M.T)
    (h : ∀ᵐ w ∂(M.toSamplerData.proposal.prod unitDraw),
      (D.schedule ()).draw j x w ∈ A ∧
      (D.presentation ()).draw j (D.encode x) w = D.encode ((D.schedule ()).draw j x w)) :
    ∀ᵐ w ∂(M.toSamplerData.proposal.prod unitDraw), ∀ p : Fin r → Mix.Weight,
      (D.gateSchedule G p).draw j x w ∈ A ∧
      Gate.draw M G p (D.encode x) ((D.presentation ()).draw j (D.encode x)) w =
        D.encode ((D.gateSchedule G p).draw j x w) :=
  Gate.draw_coupling M G D.measurable_encode x _ _ hx h

def gatePresentation (p : Fin r → Mix.Weight) : Conull.Presentation (D.gateSchedule G p) E where
  encode := D.encode
  measurable_encode := D.measurable_encode
  rank := z
  measurable_rank := D.base_rank
  rank_encode := D.rank_encode
  draw j x := Gate.draw M G p x ((D.presentation ()).draw j x)
  measurable_draw j := Gate.measurable_draw M _ (measurable_const (a := p)) measurable_fst
    ((D.presentation ()).measurable_draw j) measurable_snd
  intertwine j := by
    filter_upwards [(D.presentation ()).intertwine j] with x hx
    rw [D.encode_eq] at hx
    have h := D.gate_coupling G (Set.mem_univ x) j (hx.mono fun _ hw => ⟨Set.mem_univ _,hw⟩)
    exact h.mono fun _ hw => (hw p).2

/-- The attempted kernel on the target space, before the strict rank test. -/
def screenKernel (p : Fin r → Mix.Weight) (j : Fin M.T) : Kernel E E :=
  @Gate.kernel _ _ (K () j) (D.base_markov j) (G.prob p) (G.section_measurable p)

/-- A single lift of every filtered kernel in the family. -/
def screened : Lift M π z (D.screenKernel G) where
  encode := D.encode
  measurable_encode := D.measurable_encode
  map_prior := D.map_prior
  rank_encode := D.rank_encode
  schedule := D.gateSchedule G
  presentation := D.gatePresentation G
  encode_eq _ := rfl
  realizes p := by
    refine ⟨D.map_prior,rfl,fun j x => ?_⟩
    let := D.base_markov j
    exact Gate.draw_law M G p _ x _ ((D.presentation ()).measurable_draw j).of_uncurry_left
      (D.draw_law () j x)
  reversible p j := by
    let := (D.schedule ()).markov j
    exact Gate.reversible _ _ ((G.pull D.encode D.measurable_encode).section_measurable p)
      (D.reversible () j)
      ((G.pull D.encode D.measurable_encode).symm p)

theorem screen_measurable_draw (j : Fin M.T) :
    Measurable (fun q : (Fin r → Mix.Weight) × Point d × Point d × ℝ =>
      ((D.screened G).schedule q.1).draw j q.2.1 q.2.2) :=
  Gate.measurable_draw M (G.pull D.encode D.measurable_encode) measurable_fst
    measurable_snd.fst ((D.schedule ()).measurable_draw j) measurable_snd.snd

theorem gate_measurable_target (j : Fin M.T) :
    Measurable (fun q : (Fin r → Mix.Weight) × E × Point d × ℝ =>
      ((D.screened G).presentation q.1).draw j q.2.1 q.2.2) :=
  Gate.measurable_draw M G measurable_fst measurable_snd.fst
    ((D.presentation ()).measurable_draw j) measurable_snd.snd

instance gateJoint : (D.screened G).Joint where
  smooth n := Mix.measurable_birth
    (Ω := (Fin r → Mix.Weight) × (Label n → Point d) × EventNoise M.toSamplerData n × Label n)
    (n := n) (p := Prod.fst) (D.screened G).schedule (D.screen_measurable_draw G)
    measurable_fst measurable_snd.fst measurable_snd.snd.fst measurable_snd.snd.snd
  target n := Mix.measurable_targetBirth
    (Ω := (Fin r → Mix.Weight) × (Label n → E) × EventNoise M.toSamplerData n × Label n)
    (n := n) (p := Prod.fst) (D.screened G).presentation D.base_rank (D.screened G).rank_eq
    (D.gate_measurable_target G)
    measurable_fst measurable_snd.fst measurable_snd.snd.fst measurable_snd.snd.snd

instance gateStable : (D.screened G).Stable where
  common hp := by
    obtain ⟨A,hm,ha,hg,h⟩ := D.exists_stable hp
    refine ⟨A,hm,ha,hg,fun p x hx => ⟨(hg x hx).2,fun j => ?_⟩⟩
    have hbase := (h () x hx).2 j
    rw [D.encode_eq] at hbase
    exact (D.gate_coupling G hx j hbase).mono fun _ hw => hw p

/-- Pointwise Lipschitz gates use the same simulator. -/
abbrev gated (F : FilterFamily E r) := D.screened F.toScreen

abbrev gateKernel (F : FilterFamily E r) := D.screenKernel F.toScreen

theorem gate_measurable_draw (F : FilterFamily E r) (j : Fin M.T) :
    Measurable (fun q : (Fin r → Mix.Weight) × Point d × Point d × ℝ =>
      ((D.gated F).schedule q.1).draw j q.2.1 q.2.2) :=
  D.screen_measurable_draw F.toScreen j

end ParticleReview.Menu.Lift
