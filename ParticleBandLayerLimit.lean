module

public import ParticleBandFraction
import StoppingMeasurability
import StoppingPath

/-! # Live layers from one moving rank test

An offset D shifts the scaled deficit by −D. Taking the positive
part then gives the limit of the scaled outside fraction. This
projection is continuous even when the deficit law has an atom at D. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

/-- The live fraction at or above the moving level includes all labels
tied at that level, after replacement at the strict hit. -/
theorem band_layer_of_test (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (D : ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : TendstoInDistribution (fun n ω =>
      (r (t n) + D * bandWidth n (t n) -
        gridTotal (.gaussian M) (rankMark M (r (t n) + D * bandWidth n (t n))) n ω
          (stopIndex M.toSamplerData n ω (δ n))) / bandWidth n (t n))
      atTop id (runLaw M.toSamplerData) ν) :
    TendstoInDistribution (fun n ω => sqrt (population n * r (t n)) *
      (1 - liveMean M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n))
        (rankMark M (r (t n) + D * bandWidth n (t n)))))
      atTop (fun z => max 0 (z - D)) (runLaw M.toSamplerData) ν := by
  let S := RefreshSchedule.gaussian M
  let K := fun n ω => stopIndex M.toSamplerData n ω (δ n)
  let a := fun n => r (t n) + D * bandWidth n (t n)
  let G := fun n ω => gridTotal S (rankMark M (a n)) n ω (K n ω)
  let X := fun n ω => (a n - G n ω) / bandWidth n (t n)
  let Y := fun n ω => sqrt (population n * r (t n)) *
    (1 - liveMean M.toSamplerData n ω (K n ω) (rankMark M (a n)))
  let Z := fun n ω => Y n ω - max 0 (X n ω - D)
  have hm (n) : Measurable (Z n) := by
    have hk := measurable_id.prodMk (measurable_stopIndex M.toSamplerData n (δ n))
    have hg := (measurable_from_prod_countable_left
      (f := fun p : Noise M.toSamplerData n × ℕ => gridTotal S (rankMark M (a n)) n p.1 p.2)
      (measurable_gridTotal S (rankMark_measurable M (a n)) n)).comp hk
    have hx : Measurable (X n) := (hg.const_sub (a n)).div_const (bandWidth n (t n))
    have hy := (measurable_from_prod_countable_left
      (f := fun p : Noise M.toSamplerData n × ℕ =>
        liveMean M.toSamplerData n p.1 p.2 (rankMark M (a n)))
      (fun i => measurable_liveMean M.toSamplerData n i (rankMark_measurable M (a n)))).comp hk
    have hy' : Measurable (Y n) := (hy.const_sub 1).const_mul (sqrt (population n * r (t n)))
    exact hy'.sub (measurable_const.max (hx.sub_const D))
  have hz (ε : ℝ) (he : 0 < ε) : Tendsto (fun n =>
      runLaw M.toSamplerData n {ω | ε ≤ |Z n ω - 0|}) atTop (𝓝 0) := by
    have hp := ENNReal.tendsto_ofReal (band_fraction M hδ hd ht he)
    rw [ENNReal.ofReal_zero] at hp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
      (fun _ => bot_le) (fun n => ?_)
    rw [ofReal_measureReal]
    apply measure_mono
    intro ω hω
    have hw := bandWidth_pos n (t n)
    have hid : X n ω - D = (r (t n) - G n ω) / bandWidth n (t n) := by
      unfold X a
      field_simp
      ring
    change ε ≤ |Y n ω - max 0 (X n ω - D) - 0| at hω
    rw [sub_zero,hid] at hω
    exact ⟨a n,hω⟩
  change TendstoInDistribution X atTop id (runLaw M.toSamplerData) ν at h
  change TendstoInDistribution Y atTop _ (runLaw M.toSamplerData) ν
  simpa only [Z,id_eq,sub_add_cancel,zero_add] using continuous_comp_slutsky_rows
    (g := fun p : ℝ × ℝ => p.2 + max 0 (p.1 - D)) (by fun_prop) h hm hz

end ParticleReview.Shrinking
