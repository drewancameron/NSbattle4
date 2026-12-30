module

public import ParticleMixDraw
public import ParticleMenuNative

/-! # A common lift of all continuously mixed proposals

Both realizations select the same branch and read the same remaining
attempt block. The weight is fixed for the entire birth. Each attempt
uses a fresh coin and the two branch kernels may vary by attempt. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Menu.Lift
open ParticleReview.Mix

variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {π : Measure E} {z : E → ℝ} {K : Bool → Fin M.T → Kernel E E}
    (D : Lift M π z K)

def mixedSchedule (p : Weight) : RefreshSchedule M where
  kernel j := Mix.kernel p (fun b => (D.schedule b).kernel j)
  markov j := Mix.markov p _ (fun b => (D.schedule b).markov j)
  draw j x := Mix.draw M p (fun b => (D.schedule b).draw j x)
  measurable_draw j := by
    exact Mix.measurable_draw M (Ω := Point d × Point d × ℝ)
      (g := fun b t => (D.schedule b).draw j t.1)
      (measurable_const (a := p))
      (fun b => ((D.schedule b).measurable_draw j).comp (measurable_fst.fst.prodMk measurable_snd))
      measurable_snd
  law j x := Mix.draw_law M p _ x _ (fun b => ((D.schedule b).measurable_draw j).of_uncurry_left)
    (fun b => (D.schedule b).law j x)

theorem mixed_intertwine (j : Fin M.T) :
    ∀ᵐ x ∂M.prior, ∀ᵐ w ∂(M.toSamplerData.proposal.prod unitDraw), ∀ p : Weight,
      Mix.draw M p (fun b => (D.presentation b).draw j (D.encode x)) w =
        D.encode ((D.mixedSchedule p).draw j x w) := by
  filter_upwards [ae_all_iff.mpr fun b => (D.presentation b).intertwine j] with x hx
  refine Mix.draw_ae M D.encode (fun b => (D.schedule b).draw j x)
    (fun b => (D.presentation b).draw j (D.encode x)) ?_
  intro b
  simpa only [D.encode_eq] using hx b

include D in
theorem measurable_rank : Measurable z := by
  rw [← D.rank_eq true]
  exact (D.presentation true).measurable_rank

def mixedPresentation (p : Weight) : Conull.Presentation (D.mixedSchedule p) E where
  encode := D.encode
  measurable_encode := D.measurable_encode
  rank := z
  measurable_rank := D.measurable_rank
  rank_encode := D.rank_encode
  draw j y := Mix.draw M p (fun b => (D.presentation b).draw j y)
  measurable_draw j := by
    exact Mix.measurable_draw M (Ω := E × Point d × ℝ)
      (g := fun b t => (D.presentation b).draw j t.1)
      (measurable_const (a := p))
      (fun b => ((D.presentation b).measurable_draw j).comp
        (measurable_fst.fst.prodMk measurable_snd)) measurable_snd
  intertwine j := (D.mixed_intertwine j).mono fun _ hx => hx.mono fun _ hw => hw p

/-- One encoding and one measurable family of draws work for every weight. -/
def mixed : Lift M π z (fun p : Weight => fun j => Mix.kernel p (fun b => K b j)) where
  encode := D.encode
  measurable_encode := D.measurable_encode
  map_prior := D.map_prior
  rank_encode := D.rank_encode
  schedule := D.mixedSchedule
  presentation := D.mixedPresentation
  encode_eq _ := rfl
  realizes p := ⟨D.map_prior,rfl,fun j y => Mix.draw_law M p _ y _
    (fun b => ((D.presentation b).measurable_draw j).of_uncurry_left)
    (fun b => D.draw_law b j y)⟩
  reversible p j := Mix.reversible p _ (fun b => (D.schedule b).markov j)
    (fun b => D.reversible b j)

theorem mixed_measurable_draw (j : Fin M.T) :
    Measurable (fun q : Weight × Point d × Point d × ℝ =>
      (D.mixed.schedule q.1).draw j q.2.1 q.2.2) := by
  exact Mix.measurable_draw M (Ω := Weight × Point d × Point d × ℝ)
      (g := fun b t => (D.schedule b).draw j t.2.1) measurable_fst
    (fun b => ((D.schedule b).measurable_draw j).comp
      (measurable_fst.snd.fst.prodMk measurable_snd)) measurable_snd.snd

theorem mixed_measurable_target_draw (j : Fin M.T) :
    Measurable (fun q : Weight × E × Point d × ℝ =>
      (D.mixed.presentation q.1).draw j q.2.1 q.2.2) := by
  exact Mix.measurable_draw M (Ω := Weight × E × Point d × ℝ)
      (g := fun b t => (D.presentation b).draw j t.2.1) measurable_fst
    (fun b => ((D.presentation b).measurable_draw j).comp
      (measurable_fst.snd.fst.prodMk measurable_snd)) measurable_snd.snd

end ParticleReview.Menu.Lift
