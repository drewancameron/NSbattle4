module

public import ParticleBandKernel
public import ParticleOccupancyContinue
import all ParticleFineHazard
import MetropolisBirth

/-! # One-birth prediction for moving targets near the peak

The relative error applies to all measurable targets in a strict rank
cut, including null targets. The condition on the maximum is weak at
the cut, so every tied survivor remains eligible. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d}

theorem band_hazard (hx : M.V x = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ {A : Set (Point d)} {a : ℝ}, MeasurableSet A → 0 < a →
      (∀ y ∈ A, M.mass y < a) → ∀ {n k : ℕ} {ω : Noise M.toSamplerData n},
      ω ∈ occupancyMissed M A n k → a ≤ currentMass M n ω k → currentMass M n ω k ≤ b →
      |survivorBirthMean M.toSamplerData (live M.toSamplerData n ω k) (ω.2 k).1
        (A.indicator (fun _ => (1:ℝ))) - fineRate M x * M.prior.real A| ≤
        ε * M.prior.real A := by
  obtain ⟨C,b,hC,hb,h⟩ := band_walk_hazard M hx
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have ht : Tendsto (fun q : ℝ => C * q^(1/(d:ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (by positivity : 1 / (d:ℝ) ≠ 0),mul_zero] using
      ((show Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).rpow_const
        (Or.inr (by positivity : 0 ≤ 1 / (d:ℝ)))).const_mul C
  obtain ⟨b',hb',hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (ht.eventually_le_const he)
  refine ⟨min b b',lt_min hb hb',?_⟩
  intro A a hA ha hcut n k ω hz hq hq'
  let X := live M.toSamplerData n ω k
  let i := victim M.toSamplerData X (ω.2 k).1
  let g := A.indicator (fun _ => (1:ℝ))
  have hg : Measurable g := measurable_const.indicator hA
  have hv : M.mass (X i) = currentMass M n ω k :=
    ProofPlan.revealedMass_succ M M.likelihood_lt_iff_mass_lt n ω k
  have hm := h (ha.trans_le hq) (hq'.trans (min_le_left ..)) hA
    (fun y hy => (hcut y hy).trans_le hq)
  refine fine_survivor_average (F := fun j : Label n => walkTest M.toSamplerData
    (M.likelihood (X i)) g (X j)) ?_ i
  intro j
  rw [walkTest_eq_replacementTest M M.likelihood_lt_iff_mass_lt _ _ hg
    (mode_indicator_bound A),hv]
  have hbq : C * currentMass M n ω k ^ (1/(d:ℝ)) ≤ ε :=
    hs ⟨ha.trans_le hq,hq'.trans (min_le_right ..)⟩
  exact (hm (X j) (hz k le_rfl j) (mass_live_le_currentMass M n ω k j)).trans
    (mul_le_mul_of_nonneg_right hbq measureReal_nonneg)

end ParticleReview.Shrinking
