module

public import ParticleMeshHitEllipsoid

/-! # The strict hit at the population mesh

The expansion uses the exact deterministic crossing, the Gaussian row's
normalized remainder and the empirical rank moment at a deterministic
index. It does not assume a limiting rank law or independence. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {m : Point d} {δ t : ℕ → ℝ} {ρ : ℝ}

/-- Coefficient of the leading likelihood deficit in prior mass coordinates. -/
def meshPeakCoefficient (m : Point d) : ℝ :=
  (meshEllipsoidMass M m)^(-peakExponent M)

theorem meshPeakCoefficient_pos (m : Point d) : 0 < meshPeakCoefficient M m :=
  rpow_pos_of_pos (meshEllipsoidMass_pos M m) _

/-- The root-population evidence fluctuation has multiplier N^(p−1/2)/Z. -/
theorem mesh_time_expansion (hm : M.V m = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hdim : 4*M.b ≤ (d:ℝ)) (ε : ℝ) (hε : 0 < ε) :
    let p := peakExponent M
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |(population n)^p * (t n - firstHitTime M (δ n) n ω) -
        (population n)^(p-1/2) * (sqrt (population n) *
          (normalizedRemainder M δ n ω - M.evidence)) / M.evidence -
        meshPeakCoefficient M m * (meshMoment M p n ω (meshIndex (ρ * M.evidence) n) -
          (ρ * M.evidence)^p / (p+1))|}) atTop (𝓝 0) := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  exact mesh_time_expansion_of_peak M hδ hr hρ ht (peakExponent_pos M)
    ((div_le_iff₀ hd).mpr (by linarith)) le_rfl (meshPeak_ellipsoid M hm) ε hε

theorem mesh_time_critical (hm : M.V m = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hdim : (d:ℝ) = 4*M.b) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |sqrt (population n) * (t n - firstHitTime M (δ n) n ω) -
        sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence) / M.evidence -
        meshPeakCoefficient M m * (meshMoment M (1/2) n ω (meshIndex (ρ * M.evidence) n) -
          sqrt (ρ * M.evidence) / (1/2+1))|}) atTop (𝓝 0) :=
  mesh_time_critical_of_peak M hδ hr hρ ht hdim (meshPeak_ellipsoid M hm) ε hε

theorem mesh_time_supercritical (hm : M.V m = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hdim : 4*M.b < (d:ℝ)) (ε : ℝ) (hε : 0 < ε) :
    let p := peakExponent M
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |(population n)^p * (t n - firstHitTime M (δ n) n ω) -
        meshPeakCoefficient M m * (meshMoment M p n ω (meshIndex (ρ * M.evidence) n) -
          (ρ * M.evidence)^p / (p+1))|}) atTop (𝓝 0) :=
  mesh_time_supercritical_of_peak M hδ hr hρ ht hdim (meshPeak_ellipsoid M hm) ε hε

end ParticleReview.Shrinking
