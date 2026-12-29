module

public import ParticleMeshRank
public import BirthMartingale
public import ParticleLateCutoffDrift
import CutoffDynamics

/-! # Strict live counts on the Gaussian row

Until the strict cut is full, the next victim is outside it even in a tie.
Consequently every inside label is available as a parent. The strict count
increases by the newborn indicator and remains constant after clearance. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {n k : ℕ} {ω : Noise M.toSamplerData n} {a C : ℝ}

/-- Number of live labels strictly inside rank a, counting every copy. -/
def strictCount (M : Model d) (a : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  ∑ i, rankMark M a (live M.toSamplerData n ω k i)

theorem strictCount_mesh (M : Model d) (a : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    strictCount M (a / population n) n ω k = population n *
      min 1 (meshTotal M a n ω k / (population n * remainingWeight n k)) := by
  rw [← (meshTotal_bridge M a n ω k).2,liveMean,population,mul_div_cancel₀ _ (by positivity)]
  rfl

theorem measurable_strictCount_deletion (M : Model d) (a : ℝ) (n k : ℕ) :
    Measurable[deletionSigma M.toSamplerData n k] (fun ω => strictCount M a n ω k) := by
  let : MeasurableSpace (Noise M.toSamplerData n) := deletionSigma M.toSamplerData n k
  exact Finset.measurable_fun_sum _ fun _ _ =>
    (rankMark_measurable M a).comp (measurable_live_deletionHistory M.toSamplerData n k).eval

theorem measurable_currentMass_deletion (M : Model d) (n k : ℕ) :
    Measurable[deletionSigma M.toSamplerData n k] (fun ω => currentMass M n ω k) := by
  let : MeasurableSpace (Noise M.toSamplerData n) := deletionSigma M.toSamplerData n k
  let f (i : Label n) (ω : Noise M.toSamplerData n) := M.mass (live M.toSamplerData n ω k i)
  have hf (i : Label n) : Measurable[deletionSigma M.toSamplerData n k] (f i) :=
    M.measurable_mass.comp (measurable_live_deletionHistory M.toSamplerData n k).eval
  convert Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hf i) using 1
  ext ω
  exact (Finset.sup'_apply Finset.univ_nonempty f ω).symm

theorem strictCount_nonneg (M : Model d) (a : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    0 ≤ strictCount M a n ω k :=
  Finset.sum_nonneg fun _ _ => rankMark_nonneg ..

theorem strictCount_le (M : Model d) (a : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    strictCount M a n ω k ≤ population n := by
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (le_abs_self _).trans (rankMark_bound M a (live M.toSamplerData n ω k i))).trans_eq
  simp [Label,population]

theorem strictCount_full (h : currentMass M n ω k < a) :
    strictCount M a n ω k = population n := by
  have hs (i) : rankMark M a (live M.toSamplerData n ω k i) = 1 :=
    ite_eq_left ((mass_live_le_currentMass M n ω k i).trans_lt h)
  simp [strictCount,hs,Label,population]

theorem strictCount_succ (h : a ≤ currentMass M n ω k) :
    strictCount M a n ω (k+1) =
      strictCount M a n ω k + rankMark M a (birth M.toSamplerData n ω (k+1)) := by
  have he : M.mass (deleted M.toSamplerData n ω (k+1)) = currentMass M n ω k :=
    ProofPlan.revealedMass_succ M M.likelihood_lt_iff_mass_lt n ω k
  have hz : rankMark M a (deleted M.toSamplerData n ω (k+1)) = 0 :=
    ite_eq_right (h.trans_eq he.symm).not_gt
  have hu := liveSum_succ_sub M.toSamplerData n ω k (rankMark M a)
  rw [hz,sub_zero] at hu
  exact (sub_eq_iff_eq_add'.mp hu)

theorem strictCount_mono (M : Model d) (a : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    Monotone (strictCount M a n ω) := by
  apply monotone_nat_of_le_succ
  intro k
  rcases le_or_gt a (currentMass M n ω k) with h|h
  · rw [strictCount_succ h]
    exact le_add_of_nonneg_right (rankMark_nonneg ..)
  rw [strictCount_full ((antitone_currentMass M n ω (Nat.le_succ k)).trans_lt h)]
  exact strictCount_le ..

end ParticleReview.Shrinking
