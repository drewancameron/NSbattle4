module

public import ParticleOccupancyStopTimeNecessary
public import ParticleOccupancyCutoff

/-! # Exact criterion for uncorrected Gaussian time below the population mesh

Take a positive tolerance with Nδ tending to zero. With p = 2b/d and
R = 1 + max 0 (log (1/(Nδ))), the condition √N/(NR)^p → 0 is necessary
and sufficient both for a centered Gaussian time limit and for the G3
time pivot. It always holds at and below dimension 4b. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real NestedSampling
open scoped Topology NNReal
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

theorem submesh_time_gap (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {p : ℝ} (hp : 0 < p) (hpeak : p ≤ peakExponent M) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ (population n)^p *
      |t n - firstHitTime M (δ n) n ω -
        (log (normalizedRemainder M δ n ω) - log M.evidence)|}) atTop (𝓝 0) :=
  submesh_time_gap_of_cutoff M hδ hρ ht (submesh_cutoff M hδ hρ) hp hpeak ε hε

/-- At this exponent the scaled error above dimension 4b vanishes
for every tolerance below the mesh by a diverging factor. -/
theorem submesh_time_vanish (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hdim : 4 * M.b < (d:ℝ)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ (population n)^(peakExponent M) * |t n - firstHitTime M (δ n) n ω|}) atTop (𝓝 0) :=
  submesh_time_vanish_of_cutoff M hδ hρ ht (submesh_cutoff M hδ hρ) hdim ε hε

/-- Raw time and fitted time on the same strict prefix. The sign is
deterministic crossing minus observed time. -/
theorem submesh_time_of_ratio (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hratio : Tendsto (occupancyTimeRatio M δ) atTop (𝓝 0)) :
    let D := fun n ω => t n - firstHitTime M (δ n) n ω
    let K := fun n ω => stopIndex M.toSamplerData n ω (δ n)
    TendstoInDistribution (fun n ω => sqrt (population n) * D n ω)
      atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 (lateVariance M / M.evidence ^ 2).toNNReal) ∧
    TendstoInDistribution (fun n ω => stoppedTotal M (hδ n) n ω * D n ω /
      g3EvidenceSE M n (K n ω) ω) atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) :=
  submesh_time_clt_of_upper M hδ hρ ht
    (occupancy_upper M hδ (mesh_tolerance_zero hρ) 1 (hρ.eventually_le_const zero_lt_one)) hratio

theorem submesh_time_clt (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hdim : (d:ℝ) ≤ 4 * M.b) :
    let D := fun n ω => t n - firstHitTime M (δ n) n ω
    let K := fun n ω => stopIndex M.toSamplerData n ω (δ n)
    TendstoInDistribution (fun n ω => sqrt (population n) * D n ω)
      atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 (lateVariance M / M.evidence ^ 2).toNNReal) ∧
    TendstoInDistribution (fun n ω => stoppedTotal M (hδ n) n ω * D n ω /
      g3EvidenceSE M n (K n ω) ω) atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) :=
  submesh_time_clt_of_cutoff M hδ hρ ht (submesh_cutoff M hδ hρ) hdim

/-- Even permitting a centered Gaussian limit with variance zero gives
exactly the same criterion as the fitted standard normal pivot. -/
theorem submesh_time_iff (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    (∃ v : ℝ≥0, TendstoInDistribution
      (fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 v)) ↔
      Tendsto (occupancyTimeRatio M δ) atTop (𝓝 0) :=
  ⟨fun ⟨_,h⟩ => submesh_time_necessary M hδ hρ ht h,
    fun h => ⟨_,(submesh_time_of_ratio M hδ hρ ht h).1⟩⟩

theorem submesh_time_pivot_iff (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    TendstoInDistribution (fun n ω => stoppedTotal M (hδ n) n ω *
      (t n - firstHitTime M (δ n) n ω) /
      g3EvidenceSE M n (stopIndex M.toSamplerData n ω (δ n)) ω)
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) ↔
      Tendsto (occupancyTimeRatio M δ) atTop (𝓝 0) :=
  ⟨submesh_time_pivot_necessary M hδ hρ ht zero_lt_one,
    fun h => (submesh_time_of_ratio M hδ hρ ht h).2⟩

end ParticleReview.Shrinking
