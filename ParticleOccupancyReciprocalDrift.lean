module

public import ParticleOccupancyReciprocalCount
import all ParticleLateCutoffDrift
import MetropolisBirth
import KernelComparison

/-! # One-step reciprocal drift before strict clearance -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {n k : ℕ} {ω : Noise M.toSamplerData n} {a C : ℝ}

/-- Survivor prediction before a strict clearance, without any additive
error from replacing the surviving parents by the whole live cloud. -/
theorem strictCount_prediction (hC : WalkBound M C) (h : a ≤ currentMass M n ω k) :
    (1 - C * currentMass M n ω k) * strictCount M a n ω k / population n ≤
      survivorBirthMean M.toSamplerData (live M.toSamplerData n ω k) (ω.2 k).1 (rankMark M a) := by
  let D := M.toSamplerData
  let X := live D n ω k
  let i := victim D X (ω.2 k).1
  let q := currentMass M n ω k
  let f := rankMark M a
  have hq : 0 ≤ q := measureReal_nonneg.trans (mass_live_le_currentMass M n ω k i)
  have he : M.mass (X i) = q :=
    ProofPlan.revealedMass_succ M M.likelihood_lt_iff_mass_lt n ω k
  have hz : f (X i) = 0 := ite_eq_right (h.trans_eq he.symm).not_gt
  have hs : strictCount M a n ω k = ∑ j : Fin (n+1), f (X (i.succAbove j)) := by
    rw [show strictCount M a n ω k = ∑ j, f (X j) from rfl,
      Fin.sum_univ_succAbove (fun j => f (X j)) i,hz,zero_add]
  let g := walkTest D (D.likelihood (X i)) f
  have hg (x) : max 0 ((1-C*q) * f x) ≤ g x := by
    change _ ≤ walkTest M.toSamplerData (M.likelihood (X i)) (rankMark M a) x
    rw [walkTest_eq_replacementTest M M.likelihood_lt_iff_mass_lt _ _
      (rankMark_measurable M a) (rankMark_bound M a),he]
    refine max_le ?_ (rank_kernel_lower hC a hq x)
    suffices ∀ j : ℕ, 0 ≤ (attemptTest M q)^[j] f from this M.T x
    intro j
    induction j with
    | zero => exact rankMark_nonneg M a
    | succ j ih => simpa only [Function.iterate_succ_apply'] using attemptTest_nonneg M q ih
  change (1-C*q) * strictCount M a n ω k / population n ≤
    (∑ j : Fin (n+1), g (X (i.succAbove j))) / ((n:ℝ)+1)
  rw [hs,Finset.mul_sum]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ =>
    (le_max_right _ _).trans (hg (X (i.succAbove j)))) (by unfold population; positivity)).trans ?_
  exact div_le_div_of_nonneg_left
    (Finset.sum_nonneg fun _ _ => (le_max_left _ _).trans (hg _)) (by positivity)
    (by unfold population; linarith)

namespace Reciprocal

/-- The statistic vanishes at clearance. Truncating the denominator at one
bounds it globally without changing any value on prefixes with two hits. -/
def value (M : Model d) (a : ℝ) (n k : ℕ) (ω : Noise M.toSamplerData n) :=
  if a ≤ currentMass M n ω k then 1 / max 1 (strictCount M a n ω k - 1) else 0

theorem measurable_value (M : Model d) (a : ℝ) (n k : ℕ) :
    Measurable[deletionSigma M.toSamplerData n k] (value M a n k) := by
  let : MeasurableSpace (Noise M.toSamplerData n) := deletionSigma M.toSamplerData n k
  exact Measurable.ite (measurableSet_le measurable_const (measurable_currentMass_deletion M n k))
    (measurable_const.div (measurable_const.max
      ((measurable_strictCount_deletion M a n k).sub_const _))) measurable_const

theorem value_bounds (M : Model d) (a : ℝ) (n k : ℕ) (ω : Noise M.toSamplerData n) :
    value M a n k ω ∈ Set.Icc (0:ℝ) 1 := by
  unfold value
  split
  · exact ⟨by positivity,one_div_le_one_div_of_le zero_lt_one (le_max_left ..) |>.trans_eq
      (by norm_num)⟩
  exact ⟨le_rfl,zero_le_one⟩

private theorem algebra {c p z x : ℝ} (hc : 2 ≤ c) (hp : x*c ≤ p) (hz : z = 0 ∨ z = 1) :
    1 / (c + z - 1) + 1 / (c-1) / c * (z-p) ≤ 1 / (c-1) * Real.exp (-x) := by
  have h1 : 0 < c-1 := by linarith
  have h0 : 0 < c := by linarith
  have he : 1 / (c + z - 1) = 1 / (c-1) - 1 / (c-1) / c * z := by
    rcases hz with rfl|rfl
    · ring
    rw [add_sub_cancel_right]
    field_simp
  rw [he]
  have hb := mul_le_mul_of_nonneg_left hp (show 0 ≤ 1 / (c-1) / c by positivity)
  rw [mul_comm x,← mul_assoc,div_mul_cancel₀ _ h0.ne'] at hb
  linarith only [hb,mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg x)
    (show 0 ≤ 1 / (c-1) by positivity)]

/-- A pointwise inequality with the true centered birth increment. The
coefficient is known before the survivor index or any attempt is drawn. -/
theorem step (hC : WalkBound M C) (hc : 2 ≤ strictCount M a n ω k) :
    value M a n (k+1) ω + value M a n k ω / max 1 (strictCount M a n ω k) *
      birthInnovation M.toSamplerData n k (rankMark M a) ω ≤
    value M a n k ω * Real.exp (-((1-C*currentMass M n ω k) / population n)) := by
  rcases lt_or_ge (currentMass M n ω k) a with h|h
  · have ht := (antitone_currentMass M n ω (Nat.le_succ k)).trans_lt h
    simp [value,h.not_ge,ht.not_ge]
  let z := rankMark M a (birth M.toSamplerData n ω (k+1))
  have hz : z = 0 ∨ z = 1 := by unfold z rankMark cutTest; split <;> simp
  have hc' : 1 ≤ strictCount M a n ω k - 1 := by linarith
  have ht : value M a n (k+1) ω ≤ 1 / (strictCount M a n ω k + z - 1) := by
    have ht' : 1 ≤ strictCount M a n ω k + z - 1 := by
      rcases hz with hz|hz <;> linarith only [hc,hz]
    unfold value
    rw [strictCount_succ h,max_eq_right ht']
    split
    · exact le_rfl
    exact one_div_nonneg.mpr (zero_le_one.trans ht')
  have hp := strictCount_prediction hC h
  rw [mul_div_right_comm] at hp
  refine (add_le_add_left ht _).trans ?_
  rw [value,ite_eq_left h,max_eq_right hc',max_eq_right (by linarith : 1 ≤ strictCount M a n ω k)]
  exact algebra hc hp hz

end Reciprocal
end ParticleReview.Shrinking
