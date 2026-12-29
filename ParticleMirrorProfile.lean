module

public import ParticleMirrorWindow

/-! # All reset times for the reflection schedule up to log 2 -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling Filter
open scoped Topology
namespace ParticleReview

variable {d : ℕ} (M : Model d) {l b : ℝ}

/-- Remaining same-family pairs when labels are reset at time l.
The profile depends only on the length of the remaining interval. -/
theorem mirrorSplitIntegral_left (hT : M.T = 1) (hl : 0 ≤ l) (hlb : l ≤ b) (hB : b ≤ log 2) :
    splitIntegral (mirrorSchedule M) l b (fun _ => 1) (fun _ => 1) = mirrorTotal (b-l) := by
  change (∫ s in Ioo l b, mirrorSplitDensity M b s) = _
  calc
    _ = ∫ s in Ioo l b, mirrorDensity (b-s) :=
      setIntegral_congr_fun measurableSet_Ioo fun _ hs =>
        mirrorSplitDensity_left M hT (hl.trans hs.1.le) hs.2.le hB
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlb,
        intervalIntegral.integral_comp_sub_left mirrorDensity, sub_self, mirrorDensity_integral]

theorem mirrorSplit_uniform (hT : M.T = 1) (hb : 0 ≤ b) (hB : b ≤ log 2) :
    let E n := supError b (fun ω l =>
      splitPairs (mirrorSchedule M) n ω l b (fun _ => 1) (fun _ => 1) - mirrorTotal (b-l))
    (∀ n, Integrable (fun ω => (E n ω)^2) (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => ∫ ω, (E n ω)^2 ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  have h := splitTimeGenealogy_integral _ (mirrorSchedule_reversible M) hb
    measurable_const measurable_const (fun _ => abs_one.le) (fun _ => abs_one.le)
  have he (n : ℕ) : supError b (fun ω l =>
      splitPairs (mirrorSchedule M) n ω l b (fun _ => 1) (fun _ => 1) -
        splitIntegral (mirrorSchedule M) l b (fun _ => 1) (fun _ => 1)) =
      supError b (fun ω l =>
        splitPairs (mirrorSchedule M) n ω l b (fun _ => 1) (fun _ => 1) - mirrorTotal (b-l)) := by
    funext ω
    unfold supError
    apply iSup_congr
    intro t
    simp only [mirrorSplitIntegral_left M hT t.property.1 t.property.2 hB]
  simp only [he] at h
  exact h

end ParticleReview
