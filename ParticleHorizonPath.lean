module

public import ParticleJointPath
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Fixed-horizon estimates for the growing path theorem

Here the horizon is fixed. ParticleHorizonPathLaw varies it downstream. Compare laws on
that same space by the Lévy–Prokhorov distance. For the raw process
use the row L² norm of the full uniform discrepancy from its polygon.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d a : ℕ} {M : Model d} {B : ℝ}
  {W : ∀ n, Noise M.toSamplerData n → ℝ → Fin a → ℝ}
  {K : ℝ → Fin a → ℝ → Fin a → ℝ} {Q : ProbabilityMeasure (LimitPaths B (Fin a))}

/-- The distance uses the sup norm over the whole time domain and
all coordinates. Both measures are on the same continuous path space. -/
def polygonDistance (M : Model d) (B : ℝ)
    (W : ∀ n, Noise M.toSamplerData n → ℝ → Fin a → ℝ)
    (Q : ProbabilityMeasure (LimitPaths B (Fin a))) (n : ℕ) : ℝ :=
  levyProkhorovDist ((runLaw M.toSamplerData n).map (pathPolygon W B n)) Q.toMeasure

theorem polygonDistance_zero (h : ScheduledPathCLT M B W K Q) :
    Tendsto (polygonDistance M B W Q) atTop (𝓝 0) := by
  obtain ⟨X,Y,hX,hY,_,_,hw⟩ := h.uniform
  have hl : TendstoInDistribution (pathPolygon W B) atTop id (runLaw M.toSamplerData)
      Q.toMeasure := by
    apply hw.congr
    · intro n
      filter_upwards [hX n] with ω he
      exact ContinuousMap.ext (fun t => he t)
    · filter_upwards [hY] with w he
      exact ContinuousMap.ext fun t => (he t).trans (by simp [pathValue,t.2])
  have hd := (LevyProkhorov.probabilityMeasureHomeomorph.continuous.tendsto _).comp hl.tendsto
  have ht := tendsto_iff_dist_tendsto_zero.mp hd
  simp only [LevyProkhorov.dist_probabilityMeasure_def, Measure.map_id] at ht
  exact ht

/-- All five errors are absolute. Use alongside ScheduledPathCLT for
integrability. In the application W is the root-population fluctuation.
The last field compares moments of the raw supremum. -/
structure PathAccuracy (M : Model d) (B : ℝ)
    (W : ∀ n, Noise M.toSamplerData n → ℝ → Fin a → ℝ)
    (K : ℝ → Fin a → ℝ → Fin a → ℝ) (Q : ProbabilityMeasure (LimitPaths B (Fin a)))
    (n p : ℕ) (ε : ℝ) : Prop where
  law : polygonDistance M B W Q n < ε
  gap : lpNorm (fun ω => pathSup B (W n ω - polygon B (n+2) (W n ω))) 2
    (runLaw M.toSamplerData n) < ε
  bias : ∀ t : ClockInterval B, ∀ i, |∫ ω, W n ω t i ∂runLaw M.toSamplerData n| < ε
  covariance : ∀ s t : ClockInterval B, ∀ i j,
    |covEntry (runLaw M.toSamplerData n) (W n) s i t j - K s i t j| < ε
  moment : ∀ j : ℕ, 0 < j → j ≤ p →
    |(∫ ω, pathSup B (W n ω) ^ j ∂runLaw M.toSamplerData n) -
      ∫ w, pathSup B (pathValue w) ^ j ∂Q.toMeasure| < ε

theorem pathAccuracy_eventually (hi : PathInput M B W) (h : ScheduledPathCLT M B W K Q)
    (p : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, PathAccuracy M B W K Q n p ε := by
  have hm := h.rawMoments
  have hsup : ∀ᶠ n in atTop, ∀ j ∈ Icc 1 p,
      |(∫ ω, pathSup B (W n ω) ^ j ∂runLaw M.toSamplerData n) -
        ∫ w, pathSup B (pathValue w) ^ j ∂Q.toMeasure| < ε := by
    apply (eventually_all_finite (finite_Icc 1 p)).mpr
    intro j hj
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hm.supMoments j hj.1) ε hε
  filter_upwards [(polygonDistance_zero h).eventually_lt_const hε,
    hi.error.2.2.eventually_lt_const hε,hm.uniformMean ε hε,hm.uniformCov ε hε,hsup]
    with n hl hg hb hc hs
  exact ⟨hl,hg,hb,hc,fun j hj hp => hs j ⟨hj,hp⟩⟩

end ParticleReview.Shrinking
