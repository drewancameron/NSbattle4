module

public import ParticleTimeHighWeights
public import ParticleTimeHighGaussian
public import ParticleTimeMatch
public import ParticleTimeGaussianLift
public import ParticleTimeAboveActual

/-! # Matching the sampling and fitted laws above the mesh

The two laws use the common scale based on the deterministic mass NδZ.
The fitted rank statistic is centered at its own mass on every row. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ}

/-- The large-mass rank endpoint implies the common nondegenerate Gaussian
limit on the finer scale, including at the critical dimension. -/
theorem match_large (M : Model d) {x : Point d} {δ t : ℕ → ℝ} (hx : M.V x = 0)
    (hl : LargeRank M x) (h : Regime M δ t)
    (hb : Tendsto (fun n => population n * δ n) atTop atTop) : Match M x δ t := by
  let p := peakExponent M
  let a := (1:ℝ)/2-p
  let s := fun n => (population n * δ n * M.evidence)^a
  let V := rareCoefficient M x * ((meshPeakCoefficient M x)^2 * timeBandStepConstant p) +
    (if p = 1/2 then 1/M.evidence else 0)^2 * lateVariance M
  let Q : ProbabilityMeasure ℝ := ⟨gaussianReal 0 V.toNNReal,inferInstance⟩
  have hpos (n) : 0 < s n := Real.rpow_pos_of_pos
    (meshMass_pos M (mul_pos (by unfold population; positivity) (h.1 n))) _
  have hat : NullSingletonClass (Q : Measure ℝ) :=
    nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr (above_variance_pos M x)).ne'
  refine ⟨s,Q,hpos,hat,(large_rows M hx h.1 h.2.1 hb h.2.2.1 h.2.2.2).1,?_⟩
  intro u v w hu hv hw
  obtain ⟨hu',hr⟩ := high_ratio M h.1 hb u hu a
  have ha := hr.mul ((Real.continuous_exp.tendsto _).comp hv)
  rw [one_mul,Real.exp_log (meshPeakCoefficient_pos M x)] at ha
  have hc := (high_evidence_weight M h.1 h.2.1 h.2.2.2).mul hw
  have hX := (hl hx h.2.2.2 u hu').1
  refine limit_map (gaussian_lift M u v
    (fun n => (population n)^p / Real.sqrt (population n) * w n) s
    (fun n y => (u n).val^a * (y - (u n).val^p / (p+1))) _
    (fun n => s n / (u n).val^a * Real.exp (v n)) (fun _ => 0) _ _ 0 _
    hX ha tendsto_const_nhds hc ?_) (high_gaussian M x)
  intro n y z
  have hu₀ : 0 < (u n).val := (u n).property
  change s n * (Real.exp (v n) * (y - (u n).val^p / (p+1)) +
    (population n)^p / Real.sqrt (population n) * w n * z) =
    s n / (u n).val^a * Real.exp (v n) * ((u n).val^a * (y - (u n).val^p / (p+1))) + 0 +
    s n * ((population n)^p / Real.sqrt (population n)) * w n * z
  field_simp
  ring

end ParticleReview.Shrinking.TimeClosure
