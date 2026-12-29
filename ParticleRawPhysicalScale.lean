module

public import ParticleFloorTransfer
public import ParticleAdaptivePhysicalScale
import all ParticleAdaptiveCutScale

/-! # Uniform bias and covariance limits for raw physical observations

Both time coordinates range independently over the fixed closed horizon.
The polygon uses the original observations at each knot. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling
namespace ParticleReview
variable {d a : ℕ} {M : Model d} {κ H : ℝ}

/-- The reference centre is always the fluid centre at the observation time. -/
def RawPhysicalScaleLimits (M : Model d) (κ H : ℝ) (F : Fin a → PhysicalTest d)
    (X : (n : ℕ) → Noise M.toSamplerData n → ℝ → Fin a → ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ i,
    Real.sqrt (population n) *
      |(∫ ω, X n ω t i ∂runLaw M.toSamplerData n) - (F i).centre M t| < ε) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H, ∀ i j,
    |population n * covariance (fun ω => X n ω s i) (fun ω => X n ω t j)
      (runLaw M.toSamplerData n) - rawPhysicalCov M κ s (F i) t (F j)| < ε)

namespace AdaptiveRule.RawPhysicalPathCLT
variable {S : AdaptiveRule M} {F : Fin a → PhysicalTest d}
    {Q : ProbabilityMeasure (LimitPaths H (Fin a))}

theorem bias_covariance (h : S.RawPhysicalPathCLT κ F Q) :
    RawPhysicalScaleLimits M κ H F (S.physicalObservation F) :=
  physical_scale_of_moments (M := M) (S.physicalObservation F)
    (fun _ t i => (F i).centre M t) h.rawMoments

theorem polygon_bias_covariance (h : S.RawPhysicalPathCLT κ F Q) :
    RawPhysicalScaleLimits M κ H F
      (fun n ω => polygon H (n+2) (S.physicalObservation F n ω)) := by
  have hp := h.polygonMoments
  rw [S.physicalPolygon_eq_scaled] at hp
  obtain ⟨hb,ht⟩ := physical_scale_of_moments (M := M)
    (fun n ω => polygon H (n+2) (S.physicalObservation F n ω))
    (fun n => polygon H (n+2) (fun u j => (F j).centre M u)) hp
  refine ⟨?_,ht⟩
  intro ε hε
  filter_upwards [hb _ (half_pos hε),physicalCentre_polygon_error M F H _ (half_pos hε)]
    with n hn hd t i
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (abs_sub_le _ (polygon H (n+2) (fun u j => (F j).centre M u) t i) _) (Real.sqrt_nonneg _)) ?_
  rw [mul_add]
  exact (add_lt_add (hn t i) (hd t i)).trans_eq (add_halves ε)

end AdaptiveRule.RawPhysicalPathCLT
end ParticleReview
