module

public import ParticleMixLift
public import ParticleMixMeasurable
public import ParticleMenuCoupling

/-! # Simultaneous coupling over all weights

First close the good set of seeds under the two original kernels at each
attempt. On that set a single full-measure event for the split noise
ensures both encoded equality and preservation of good seeds, whatever
the weight. The selector can then read the whole cloud and fresh order. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Menu.Lift
open ParticleReview.Mix

variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {π : Measure E} {z : E → ℝ} {K : Bool → Fin M.T → Kernel E E}
    (D : Lift M π z K)

instance mixedJoint : D.mixed.Joint where
  smooth n := Mix.measurable_birth
    (Ω := Weight × (Label n → Point d) × EventNoise M.toSamplerData n × Label n)
    (n := n) (p := Prod.fst) D.mixed.schedule D.mixed_measurable_draw
    measurable_fst measurable_snd.fst measurable_snd.snd.fst measurable_snd.snd.snd
  target n := Mix.measurable_targetBirth
    (Ω := Weight × (Label n → E) × EventNoise M.toSamplerData n × Label n)
    (n := n) (p := Prod.fst) D.mixed.presentation D.measurable_rank D.mixed.rank_eq
    D.mixed_measurable_target_draw
    measurable_fst measurable_snd.fst measurable_snd.snd.fst measurable_snd.snd.snd

theorem mixed_stable_ae {A : Set (Point d)} (h : ∀ b, (D.presentation b).StableSeeds A)
    {x : Point d} (hx : x ∈ A) (j : Fin M.T) :
    ∀ᵐ w ∂(M.toSamplerData.proposal.prod unitDraw), ∀ p : Weight,
      (D.mixed.schedule p).draw j x w ∈ A ∧
      (D.mixed.presentation p).draw j (D.encode x) w =
        D.encode ((D.mixed.schedule p).draw j x w) := by
  let good := fun b w => (D.schedule b).draw j x w ∈ A ∧
    (D.presentation b).draw j (D.encode x) w = D.encode ((D.schedule b).draw j x w)
  have hb : ∀ b, ∀ᵐ w ∂(M.toSamplerData.proposal.prod unitDraw), good b w := by
    intro b
    simpa only [good, D.encode_eq] using (h b x hx).2 j
  filter_upwards [Mix.split_ae M (P := good) hb] with w hw
  intro p
  change Mix.draw M p (fun b => (D.schedule b).draw j x) w ∈ A ∧
    Mix.draw M p (fun b => (D.presentation b).draw j (D.encode x)) w =
      D.encode (Mix.draw M p (fun b => (D.schedule b).draw j x) w)
  unfold Mix.draw
  split
  · exact hw true
  · exact hw false

instance mixedStable : D.mixed.Stable where
  common hp := by
    obtain ⟨A,hm,ha,hg,h⟩ := D.exists_stable hp
    refine ⟨A,hm,ha,hg,fun p x hx => ⟨(hg x hx).2,fun j => ?_⟩⟩
    exact (D.mixed_stable_ae h hx j).mono fun _ hw => hw p

end ParticleReview.Menu.Lift
