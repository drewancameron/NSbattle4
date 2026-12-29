module

public import ParticleMirrorWindow
public import ParticleMirrorPopulation
public import ParticleMirrorMixVariance
public import ParticleMirrorClear

/-! # Clock variance for one prior-reversible reflection

For each fixed level, take the population limit on the actual rows.
The unscaled record, capped clearance time and product survival use
their own expectations in the variances. The common variance factor
is strictly below the ideal value on (0, log 2]. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview
variable {d : ℕ} (M : Model d) {b H : ℝ}

def mirrorVariance (b : ℝ) :=
  (if b ≤ Real.log 2 then mirrorTotal b else mirrorRightTotal b) - b

theorem mirrorVariance_cut (hT : M.T = 1) (hb : 0 ≤ b) :
    cutVariance (mirrorSchedule M) b = mirrorVariance b := by
  unfold mirrorVariance
  split_ifs with h
  · rw [mirror_cutVariance M hT hb h,mirrorVariance_eq]
  · exact mirror_cutVariance_right M hT (lt_of_not_ge h).le

theorem mirrorVariance_mem (hb : 0 < b) (hB : b ≤ Real.log 2) :
    mirrorVariance b ∈ Ioo 0 b := by
  rw [mirrorVariance,ite_eq_left hB]
  exact mirrorVariance_bounds hb hB

theorem mirrorRecord_variance (hT : M.T = 1) (hb : 0 ≤ b) :
    let f := cutTest M (r b) (fun _ => 1)
    Tendsto (fun n => population n * variance
      (fun ω => (mirrorSchedule M).recordAt n ω b f) (runLaw M.toSamplerData n))
        atTop (𝓝 (mirrorVariance b)) := by
  rw [← mirrorVariance_cut M hT hb]
  exact strictUnitRecord_variance _ (mirrorSchedule_reversible M) hb

theorem mirrorCut_variance (hT : M.T = 1) (t : ClockInterval H) :
    Tendsto (fun n => variance (fun ω => (mirrorSchedule M).movingCutRecord n
      (fun _ => 1) ω t) (runLaw M.toSamplerData n)) atTop (𝓝 (mirrorVariance t)) := by
  rw [← mirrorVariance_cut M hT t.2.1]
  exact movingUnitCut_variance _ (mirrorSchedule_reversible M) t

theorem mirrorCapped_variance (hT : M.T = 1) (hb : b ∈ Ico 0 H) :
    let S := mirrorSchedule M
    Tendsto (fun n => population n * variance (hitTime S H b n)
      (runLaw M.toSamplerData n)) atTop (𝓝 (mirrorVariance b)) ∧
    Tendsto (fun n => population n * variance (survival S H b n)
      (runLaw M.toSamplerData n)) atTop (𝓝 (r b ^ 2 * mirrorVariance b)) := by
  rw [← mirrorVariance_cut M hT hb.1]
  exact ⟨strictHitTime_variance _ (mirrorSchedule_reversible M) hb,
    strictSurvival_variance _ (mirrorSchedule_reversible M) hb⟩

/-- At each fixed b the strict sign persists under a sufficiently small
independent prior redraw. One minorization constant works on [0,b]. -/
theorem mirrorMix_below (hT : M.T = 1) (hb : 0 < b) (hB : b ≤ Real.log 2) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ hε : ε ∈ Ioo (0:ℝ) 1,
      let A := redrawMix (mirrorSchedule M) hε
      A.Reversible ∧ (∀ s ∈ Icc 0 b, ∀ R ∈ A.moves, ScaleMinorizes M s R (ε * r b)) ∧
      0 < cutVariance A b ∧ cutVariance A b < b :=
  redrawMix_below _ hT (mirrorSchedule_reversible M) hb (mirror_below M hT hb hB)

end ParticleReview
