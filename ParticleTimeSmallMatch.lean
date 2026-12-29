module

public import ParticleTimeSmallWeights
public import ParticleTimeSmallRank
public import ParticleTimeFineIdentify
public import ParticleTimeGaussianLift

/-! # Matching the sampling and fitted laws below the mesh

The matching limit may be a Gaussian, a scaled power of an exponential,
or their independent sum. The same Gaussian coefficient is retained on
every finite row, including the rows above the critical dimension. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ}

/-- Either a finite limit of J or escape to infinity suffices. -/
theorem match_small (M : Model d) {x : Point d} {δ t : ℕ → ℝ}
    (hx : M.V x = 0) (hs : SmallRank M x) (h : Regime M δ t)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (hj : Tendsto (occupancyTimeRatio M δ) atTop atTop ∨
      ∃ j, Tendsto (occupancyTimeRatio M δ) atTop (𝓝 j)) :
    Match M x δ t := by
  obtain ⟨s,j,k,hpos,hjk,hj',hk',hl⟩ := small_sampling M hx h hr hj
  obtain ⟨he,hat⟩ := fine_match M x j k hjk
  let P := fineJointLaw M x (meshPeakCoefficient M x) (peakExponent M)
  let f := fun z : ℝ × ℝ => j * z.1 + k * z.2 / M.evidence
  let Q : ProbabilityMeasure ℝ :=
    ⟨P.map f,(Measure.isProbabilityMeasure_map_iff hl.aemeasurable_limit).mpr inferInstance⟩
  refine ⟨s,Q,hpos,hat,limit_map hl rfl,?_⟩
  intro u v w hu hv hw
  obtain ⟨hz,ha,hb⟩ := small_fit_scale M h.1 hr hj' u v hu hv
  refine limit_map (gaussian_lift M u v
    (fun n => (population n)^peakExponent M / Real.sqrt (population n) * w n)
    s (fun n y => smallScale (u n).val^peakExponent M * y) _ _ _ _ _ _ _
    (hs hx u hz) ha hb (hk'.mul hw) ?_) he.symm
  intro n y z
  have hS := smallScale_pos (u n).val
  field_simp
  ring

end ParticleReview.Shrinking.TimeClosure
