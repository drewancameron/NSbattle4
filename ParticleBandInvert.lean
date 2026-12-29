module

public import ParticleBandCutoff
public import ParticleBandScalar
import CutoffFluctuationMoment
import StoppingPath

/-! # Recovering the physical cutoff law from moving strict rank tests

At each threshold the strict lower event of the maximum is exactly a
weak lower event of a completed rank test plus the assigned weight
error. The latter vanishes on the band scale at the physical hit.
Only the scalar limit at each test level is used.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

/-- Exact comparison on every stream. At a tied maximum the strict
rank cut excludes the tied labels. -/
theorem band_cutoff_iff (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (s D : ℝ) :
    (currentMass M n ω k - r s) / bandWidth n s < D ↔
    (r s + D * bandWidth n s -
      gridTotal (.gaussian M) (rankMark M (r s + D * bandWidth n s)) n ω k) / bandWidth n s +
      (remainingWeight n k - r s) / bandWidth n s ≤ D := by
  have hw := bandWidth_pos n s
  rw [div_lt_iff₀ hw,sub_lt_iff_lt_add',← RefreshSchedule.gaussian_currentMass,
    (rankTotal_bridge (RefreshSchedule.gaussian M) (r s + D * bandWidth n s) n ω k).1,
    ← add_div,div_le_iff₀ hw]
  constructor <;> intro h <;> linarith only [h]

private theorem band_weight_small (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |(remainingWeight n (stopIndex M.toSamplerData n ω (δ n)) - r (t n)) /
        bandWidth n (t n) - 0|}) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal (band_weight_all M hδ hd ht he)
  rw [ENNReal.ofReal_zero] at h
  apply h.congr
  intro n
  rw [ofReal_measureReal]
  simp only [sub_zero,abs_div,abs_of_pos (bandWidth_pos n (t n)),
    le_div_iff₀ (bandWidth_pos n (t n))]

/-- A single moving test gives the limiting lower tail at its own level,
provided that the limiting measure has no atom at that level. -/
theorem band_cutoff_test (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (D : ℝ) (hν : ν {D} = 0)
    (h : TendstoInDistribution (fun n ω =>
      (r (t n) + D * bandWidth n (t n) -
        gridTotal (.gaussian M) (rankMark M (r (t n) + D * bandWidth n (t n))) n ω
          (stopIndex M.toSamplerData n ω (δ n))) / bandWidth n (t n))
      atTop id (runLaw M.toSamplerData) ν) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      (currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) - r (t n)) /
        bandWidth n (t n) < D}) atTop (𝓝 (ν.real (Iio D))) := by
  let K := fun n ω => stopIndex M.toSamplerData n ω (δ n)
  let a := fun n => r (t n) + D * bandWidth n (t n)
  let X := fun n ω => (a n - gridTotal (.gaussian M) (rankMark M (a n)) n ω (K n ω)) /
    bandWidth n (t n)
  let Y := fun n ω => (remainingWeight n (K n ω) - r (t n)) / bandWidth n (t n)
  have hY (n) : Measurable (Y n) :=
    ((((measurable_of_countable (remainingWeight n)).comp
      (measurable_stopIndex M.toSamplerData n (δ n))).sub_const _).div_const _)
  have hsum : TendstoInDistribution (fun n ω => X n ω + Y n ω)
      atTop id (runLaw M.toSamplerData) ν := by
    simpa only [add_zero,X,a,K] using continuous_comp_slutsky_rows
      (g := fun p : ℝ × ℝ => p.1 + p.2) (by fun_prop) h hY (band_weight_small M hδ hd ht)
  have hb : (ν.map id) (frontier (Iic D)) = 0 := by
    rwa [Measure.map_id,frontier_Iic]
  have hp := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hsum.tendsto hb
  change Tendsto (fun n => (runLaw M.toSamplerData n).map (fun ω => X n ω + Y n ω) (Iic D))
    atTop (𝓝 ((ν.map id) (Iic D))) at hp
  rw [Measure.map_id] at hp
  rw [measureReal_congr (Iio_ae_eq_Iic' hν)]
  apply ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hp).congr
  intro n
  rw [Function.comp_apply,Measure.map_apply_of_aemeasurable
    (hsum.forall_aemeasurable n) measurableSet_Iic]
  simp_rw [band_cutoff_iff M]
  rfl

/-- An atomless common limit for the moving scalar tests implies the
same weak limit for the physical maximum at the strict hit. -/
theorem band_cutoff_of_tests (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (h : ∀ D : ℝ, TendstoInDistribution (fun n ω =>
      (r (t n) + D * bandWidth n (t n) -
        gridTotal (.gaussian M) (rankMark M (r (t n) + D * bandWidth n (t n))) n ω
          (stopIndex M.toSamplerData n ω (δ n))) / bandWidth n (t n))
      atTop id (runLaw M.toSamplerData) ν) :
    TendstoInDistribution (fun n ω =>
      (currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) - r (t n)) /
        bandWidth n (t n)) atTop id (runLaw M.toSamplerData) ν := by
  refine band_of_Iio (runLaw M.toSamplerData) _ ?_ ν fun D =>
    band_cutoff_test M hδ hd ht ν D (measure_singleton _) (h D)
  intro n
  have hm := measurable_from_prod_countable_left
    (f := fun z : Noise M.toSamplerData n × ℕ => currentMass M n z.1 z.2)
    (measurable_currentMass M n)
  exact ((hm.comp (measurable_id.prodMk (measurable_stopIndex M.toSamplerData n (δ n)))).sub_const
    _).div_const _

end ParticleReview.Shrinking
