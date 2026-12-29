module

public import ParticleMirrorKernel
public import ParticleMirrorOrbit
public import ParticleMirrorUnique

/-! # Pointwise reflection response of the physical one-attempt schedule

Use the law at each seed, including zero and the self-paired midpoint.
The moving shell is excluded at equality. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview
variable {d : ℕ} (M : Model d) {s b : ℝ}

theorem mirrorResponse (hT : M.T = 1) (hs : 0 ≤ s) (hsb : s ≤ b) (x : Point d) :
    scaleResponse (fun _ => mirrorSchedule M) s b x = mirrorOrbit b s (M.mass x) := by
  have hm : Measurable (Function.uncurry (fun v y => mirrorOrbit b v (M.mass y))) :=
    (measurable_mirrorOrbit b).comp (measurable_fst.prodMk (M.measurable_mass.comp measurable_snd))
  refine clockResponse_unique (mirrorSchedule M) hm
    (fun v _ y => mirrorOrbit_abs b v _ ⟨ENNReal.toReal_nonneg,M.mass_lt_one y⟩) ?_ hs hsb x
  intro v hv y
  rw [mirrorOrbit_first hv.2 (show M.mass y ∈ Ico (0:ℝ) 1 from
    ⟨ENNReal.toReal_nonneg,M.mass_lt_one y⟩)]
  unfold cutTest
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u _
  have hf : Measurable (mirrorOrbit b u) :=
    (measurable_mirrorOrbit b).comp (measurable_const.prodMk measurable_id)
  dsimp only [supportedStep,cutTest,mirrorStep]
  rw [mirrorProduct M hT _ _ hf (mirrorOrbit_abs b u)]

theorem mirrorBackward (hT : M.T = 1) (hs : 0 ≤ s) (hsb : s ≤ b) (x : Point d) :
    refreshBackward M (mirrorSchedule M).moves s b (cutTest M (r b) (fun _ => 1)) x =
      mirrorOrbit b s (M.mass x) := by
  rw [clockResponse_eq _ hs hsb,mirrorResponse M hT hs hsb]

theorem mirrorScaleVar (hT : M.T = 1) (hs : 0 ≤ s) (hsb : s ≤ b) :
    scaleVar (fun _ => mirrorSchedule M) b s =
      (∫ z in Ioo (0:ℝ) 1, mirrorOrbit b s z ^ 2) / r s - 1 := by
  have hf : Measurable (mirrorOrbit b s) :=
    (measurable_mirrorOrbit b).comp (measurable_const.prodMk measurable_id)
  rw [scaleVar,fluidLiveMean,← M.map_mass,
    integral_map M.measurable_mass.aemeasurable (hf.pow_const 2).aestronglyMeasurable]
  congr 2
  apply integral_congr_ae
  filter_upwards with x
  rw [cutTest,← mirrorResponse M hT hs hsb]
  split_ifs with hx
  · rw [sq]
  · rw [scaleResponse_eq_zero _ hs hsb x (le_of_not_gt hx)]
    norm_num

end ParticleReview
