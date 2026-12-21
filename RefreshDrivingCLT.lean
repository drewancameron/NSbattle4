module

public import RefreshDrivingVector
public import RefreshSourceBound

/-! # Driving CLT for an ordered product of prior-reversible moves -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace NestedSampling.RefreshSchedule
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M) (hrev : S.Reversible) {H : ℝ}
include hrev

/-- The initial and birth tests can be chosen separately at each coordinate. -/
theorem generalDrivingNoise_vector_clt (hH : 0 ≤ H) (t : Fin p → ClockInterval H)
    (g : Fin p → Point d → ℝ) (U : Fin p → ℝ → Point d → ℝ)
    (hg : ∀ i, Measurable (g i)) (hL : ∀ i, MemLp (g i) 2 M.prior)
    (hcurve : ∀ i, (∀ s ∈ Icc 0 H, Measurable (U i s)) ∧
      (∃ B : ℝ, ∀ s ∈ Icc 0 H, ∀ x, |U i s x| ≤ B) ∧ UniformTimeTest H (U i)) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i =>
      S.generalDrivingNoise (t i) (g i) (U i) n ω)) atTop id
      (runLaw M.toSamplerData) (multivariateGaussian 0 (generalDrivingCovMatrix M t g U)) := by
  obtain ⟨_,hd⟩ := S.driftBound hrev hH
  exact S.generalDrivingNoise_vector_clt_of_drift hd hH t g U hg hL hcurve

/-- G2T.50 with completed births tested at their own right endpoints. -/
theorem backwardNoise_vector_clt (hH : 0 ≤ H)
    (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => S.backwardNoise (t i) (f i) n ω))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (S.xiCovMatrix t f)) := by
  obtain ⟨_,hd⟩ := S.driftBound hrev hH
  exact S.backwardNoise_vector_clt_of_drift hd hH t f hf bf

theorem completed_event_covariance_L1 (hH : 0 ≤ H)
    (f g : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    (hg : ∀ s ∈ Icc 0 H, Measurable (g s)) {B : ℝ}
    (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (bg : ∀ s ∈ Icc 0 H, ∀ x, |g s x| ≤ B)
    (u : ClockInterval H) :
    let D := M.toSamplerData
    Tendsto (fun n => (∑ k ∈ Finset.range (completed n u),
      let s := ((k:ℝ)+1)/population n
      ∫ ω, |(runLaw D n)[S.birthInnovation n k (f s) * S.birthInnovation n k (g s)
        | completedFiltration D n k] ω - testCov (fluidLiveMean M s) (f s) (g s)| ∂runLaw D n)
      / population n) atTop (𝓝 0) := by
  obtain ⟨_,hd⟩ := S.driftBound hrev hH
  exact S.completed_event_covariance_L1_of_drift hd hH f g hf hg bf bg u

theorem completedBorelTimeBirthBracketLLN_right (hH : 0 ≤ H)
    (f g : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    (hg : ∀ s ∈ Icc 0 H, Measurable (g s)) {B : ℝ}
    (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (bg : ∀ s ∈ Icc 0 H, ∀ x, |g s x| ≤ B)
    (uf : UniformTimeTest H f) (ug : UniformTimeTest H g) {ε : ℝ} (hε : 0 < ε) :
    let D := M.toSamplerData
    Tendsto (fun n => runLaw D n {ω | ∃ t : ClockInterval H, ε ≤
      |(∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) (f s) (g s)) -
        (∑ k ∈ Finset.range (completed n t), (runLaw D n)[S.birthInnovation n k
          (f ((k+1 : ℕ) / population n)) * S.birthInnovation n k (g ((k+1 : ℕ) / population n))
          | completedFiltration D n k] ω) / population n|}) atTop (𝓝 0) := by
  obtain ⟨_,hd⟩ := S.driftBound hrev hH
  exact S.completedBorelTimeBirthBracketLLN_right_of_drift hd hH f g hf hg bf bg uf ug hε

end NestedSampling.RefreshSchedule
