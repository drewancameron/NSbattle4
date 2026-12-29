module

public import ParticleMeshFlowCentre
public import ParticleMeshFlowAnalysisBase
public import ParticleMeshJointCount

/-! # Initial product and terminal discounted counts on one row -/

@[expose] public section
noncomputable section
open MeasureTheory Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (x : Point d) (l a : ℝ) (J : ℕ) (t : ℝ)

theorem meshFlow_initial (n : ℕ) (ω : Noise M.toSamplerData n) :
    meshIntervalFlow M x l a J t n 0 ω =
      meshCoeff M x (a-l) J t n * ∏ i : Label n, meshFactor M x l a J t n (ω.1 i) := by
  have hn : 0 < population n := by unfold population; positivity
  have hc : (meshHistoryCount M l a n ω 0 : ℝ) =
      ∑ i : Label n, meshCell M l a n (ω.1 i) := by
    rw [meshHistoryCount_cast,RefreshSchedule.recordMean,
      RefreshSchedule.gaussian_liveMean]
    simp only [Finset.range_zero,Finset.sum_empty,zero_div,add_zero,liveMean]
    exact mul_div_cancel₀ (∑ i : Label n, meshCell M l a n (ω.1 i)) hn.ne'
  simp only [meshIntervalFlow,meshCost,hc,Nat.cast_zero,zero_div,min_eq_left (Nat.cast_nonneg J),
    meshCoeff, meshFactor,← Complex.ofReal_prod,← Complex.ofReal_mul,← Real.exp_sum,
    ← Finset.mul_sum,← Real.exp_add]
  congr 2
  ring

theorem meshFlow_terminal (n : ℕ) (ω : Noise M.toSamplerData n)
    (hq : a / population n ≤ currentMass M n ω (completed n J)) :
    meshIntervalFlow M x l a J t n (completed n J) ω =
      (exp (-t * exp (-(J:ℝ))) : ℂ) ^ meshCellCount M l a n ω (completed n J) := by
  have he : (completed n J : ℝ) / population n = J := by
    have hv := remainingWeight_integer n J
    rw [remainingWeight,neg_div] at hv
    exact neg_injective (exp_injective hv)
  rw [meshIntervalFlow,he,min_self,meshHistoryCount_eq hq,meshCost_terminal,
    ← Complex.ofReal_pow,← exp_nat_mul]
  congr 2
  ring

end ParticleReview.Shrinking
