module

public import ParticleTotalApproximation
public import ParticleTotalIntegral
public import ParticleResponseInterchange

/-! # The completed signed total comparison (T1) for bounded Borel marks -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- Compare the physical total on the original row to a single initial
fluctuation and the completed innovations at their own event times. -/
theorem totalComparison : TotalComparison S := by
  intro hrev H _ t ht g hg bg
  obtain ⟨C,hb⟩ := bg
  obtain ⟨hm,hb',hu⟩ := totalCurve_regular S ht hg hb
  refine ⟨hm,hb',hu,?_⟩
  have hf := measurable_totalForcing S hg
  have bf := abs_totalForcing_le S hb
  have hp := totalPhysical_rowL2 S hrev ht.1 hg hb
  have hc := integrated_comparison S hrev ht.1 hf bf
  apply (hp.add hc).congr
  intro n ω
  obtain ⟨hi,hj⟩ := integrable_record_pair S hf bf n ω t
  simp only [RefreshSchedule.recordComparisonError, mul_sub]
  rw [integral_sub hi hj, totalCurve_interchange S ht.1 hg hb n ω]
  ring

end ParticleReview
