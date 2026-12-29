module

public import ParticleFineTime
import StoppingPath

/-! # G3 time pivot for a finite limiting ratio below the mesh

The numerator uses the completed evidence reported at the strict hit.
The estimated variance and the reported evidence are both taken on
that same prefix. The time limit may include a live contribution. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

theorem fine_pivot (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] {j : ℝ}
    (h : TendstoInDistribution (fun n ω => sqrt (population n) *
      (t n - firstHitTime M (δ n) n ω)) atTop (fun z => j*z.1 + z.2 / M.evidence)
      (runLaw M.toSamplerData) ν) :
    TendstoInDistribution (fun n ω => stoppedTotal M (hδ n) n ω *
      (t n - firstHitTime M (δ n) n ω) /
      g3EvidenceSE M n (stopIndex M.toSamplerData n ω (δ n)) ω)
      atTop (fun z => (M.evidence*j*z.1 + z.2) / sqrt (lateVariance M))
      (runLaw M.toSamplerData) ν := by
  let K := fun n ω => stopIndex M.toSamplerData n ω (δ n)
  let V := fun n ω => g3EvidenceVariance M n (K n ω) ω
  have hk (n) : Measurable (K n) := measurable_stopIndex ..
  have hm (n) : Measurable (V n) :=
    measurable_g3TotalCov_at_index (.gaussian M) (EvidenceBounds.likelihood M).meas
      (EvidenceBounds.likelihood M).meas n (hk n)
  have hz := continuous_comp_slutsky_rows (g := fun p : ℝ × ℝ => p.2 * p.1)
    (by fun_prop) h (measurable_evidenceAt hk) (evidenceAt_lln K)
  have hv := g3EvidenceVariance_late M (gaussian_late_stop M hδ (mesh_tolerance_zero hr))
  have hc : ContinuousAt (fun v : ℝ => (sqrt v)⁻¹) (lateVariance M) :=
    Real.continuous_sqrt.continuousAt.inv₀ (Real.sqrt_pos.mpr (lateVariance_pos M)).ne'
  have hs := continuous_comp_slutsky_rows (g := fun p : ℝ × ℝ => p.1 * p.2)
    (Y := fun n ω => (sqrt (V n ω))⁻¹)
    (c := (sqrt (lateVariance M))⁻¹) (by fun_prop) hz (fun n => (hm n).sqrt.inv) (by
      intro ε hε
      obtain ⟨u,hu,hl⟩ := Metric.continuousAt_iff.mp hc ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hv u hu)
        (fun _ => bot_le) (fun n => measure_mono ?_)
      intro ω hω
      change u ≤ |V n ω - lateVariance M|
      refine le_of_not_gt fun ht => ?_
      have hlt := hl (show dist (V n ω) (lateVariance M) < u by rwa [Real.dist_eq])
      rw [Real.dist_eq] at hlt
      exact hlt.not_ge hω)
  apply hs.congr
  · intro n
    apply ae_of_all
    intro ω
    have hy : stoppedTotal M (hδ n) n ω = evidenceAt M K n ω :=
      Option.some.inj ((reportedEvidence_of_pos M (hδ n) n ω).symm.trans
        (reportedEvidence_of_hit _ _ _ _ (stopExists_of_pos M n ω (hδ n))))
    dsimp only
    rw [hy,g3EvidenceSE,div_div_eq_mul_div]
    unfold V K
    ring
  · apply ae_of_all
    intro z
    have hpos : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
    dsimp only
    rw [← div_eq_mul_inv,mul_add,mul_div_cancel₀ _ hpos.ne',mul_assoc]

end ParticleReview.Shrinking
