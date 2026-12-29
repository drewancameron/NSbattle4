module

public import ParticleLateSmallNoise
import all ParticleLateSmallNoiseCov
import RefreshDrift
import MetropolisBirth

/-! # Discounted variance controlled by the same row's rank total

One factor of the discount pays for the live fraction in the strict cut.
The second factor sums to at most the population size. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking.High
variable {d : ℕ} {M : Model d} {n : ℕ} {a C : ℝ} {f : Point d → ℝ}

def rankTop (M : Model d) (a : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :=
  ⨆ k, gridTotal (.gaussian M) (rankMark M a) n ω k

theorem le_rankTop (M : Model d) (a : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    gridTotal (.gaussian M) (rankMark M a) n ω k ≤ rankTop M a n ω := by
  apply le_ciSup (f := fun j => gridTotal (.gaussian M) (rankMark M a) n ω j) _ k
  exact ⟨1,forall_mem_range.mpr fun j => (le_abs_self _).trans
    (abs_gridTotal _ (rankMark_bound M a) n ω j)⟩

theorem rankTop_nonneg (M : Model d) (a : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    0 ≤ rankTop M a n ω := by
  apply le_trans _ (le_rankTop M a n ω 0)
  rw [gridTotal_zero]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => rankMark_nonneg ..) (by positivity)

theorem measurable_rankTop (M : Model d) (a : ℝ) (n : ℕ) :
    Measurable (rankTop M a n) :=
  Measurable.iSup fun j => measurable_gridTotal _ (rankMark_measurable M a) n j

def discounted (n : ℕ) (f : Point d → ℝ) (i : ℕ) (x : Point d) :=
  r (((i+1:ℕ):ℝ) / population n) * f x

theorem discounted_eq (n : ℕ) (f : Point d → ℝ) (i : ℕ) (x : Point d) :
    discounted n f i x = remainingWeight n (i+1) * f x := by
  rw [discounted,r,remainingWeight,population,neg_div]

theorem abs_discounted (bf : ∀ x, |f x| ≤ 1) (n i : ℕ) (x : Point d) :
    |discounted n f i x| ≤ remainingWeight n (i+1) := by
  have hv : 0 < remainingWeight n (i+1) := exp_pos _
  rw [discounted_eq,abs_mul,abs_of_pos hv]
  exact mul_le_of_le_one_right hv.le (bf x)

private theorem prediction_square (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    (hs : ∀ x, a ≤ M.mass x → f x = 0) (i : ℕ) (X : Label n → Point d) (o : OrderCode n) :
    let g := discounted n f i
    let P := survivorRefreshMean M (.gaussian M : RefreshSchedule M).moves X o
    P (g*g) ≤ remainingWeight n (i+1)^2 * P (rankMark M a) := by
  intro g P
  let v := remainingWeight n (i+1)
  have hg : Measurable g := hf.const_mul _
  have bg (x) : |(g*g) x| ≤ v^2 := by
    rw [Pi.mul_apply,abs_mul,sq]
    exact mul_self_le_mul_self (abs_nonneg _) (abs_discounted bf n i x)
  have he (x : Point d) : (g*g) x ≤ v^2 * rankMark M a x := by
    rcases lt_or_ge (M.mass x) a with h|h
    · rw [show rankMark M a x = 1 from ite_eq_left h,mul_one]
      exact (le_abs_self _).trans (bg x)
    simp [g,discounted,hs x h,rankMark,cutTest,h.not_gt]
  have hw (z x : Point d) :
      walkTest M.toSamplerData (M.likelihood z) (g*g) x ≤
        v^2 * walkTest M.toSamplerData (M.likelihood z) (rankMark M a) x := by
    let D := M.toSamplerData
    let (w : ℝ) : ProbabilityTheory.IsMarkovKernel (metropolisKernel D w ^ D.T) :=
      kernelPower_markov _ _
    rw [walkTest_eq_kernelPower _ _ _ (hg.mul hg) bg,
      walkTest_eq_kernelPower _ _ _ (rankMark_measurable M a) (rankMark_bound M a),
      ← integral_const_mul]
    apply integral_mono_of_nonneg (ae_of_all _ fun y => mul_self_nonneg (g y)) _
      (ae_of_all _ he)
    exact (Integrable.of_bound (rankMark_measurable M a).aestronglyMeasurable _
      (ae_of_all _ (rankMark_bound M a))).const_mul _
  unfold P
  rw [RefreshSchedule.gaussian_survivorRefreshMean M _ _ (hg.mul hg) bg,
    RefreshSchedule.gaussian_survivorRefreshMean M _ _ (rankMark_measurable M a) (rankMark_bound M a)]
  simp only [survivorBirthMean,← mul_div_assoc,Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => hw _ _) (by positivity)

theorem discounted_variance (ha : a ∈ Icc (0:ℝ) 1) (hC : 0 ≤ C)
    (hc : ∀ q x, replacementTest M q (rankMark M a) x ≤ rankMark M a x + C*a)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) (hs : ∀ x, a ≤ M.mass x → f x = 0)
    (n k : ℕ) (ω : Noise M.toSamplerData n) :
    let S := RefreshSchedule.gaussian M
    let g := discounted n f
    (∑ i ∈ Finset.range k, S.birthPredictableCov n i (g i) (g i) ω) ≤
      population n * (rankTop M a n ω + (2 / population n + C*a)) := by
  intro S g
  let Y := rankTop M a n ω + (2 / population n + C*a)
  have ha0 := ha.1
  have hN : 0 < population n := by unfold population; positivity
  have hY : 0 ≤ Y := add_nonneg (rankTop_nonneg ..) (by positivity)
  have hV (i : ℕ) : S.birthPredictableCov n i (g i) (g i) ω ≤
      eventWeight n (i+1) * (population n * Y) := by
    have h := (discounted_prediction ha hC hc n i ω).trans
      (add_le_add (le_rankTop M a n ω i) le_rfl)
    refine (sub_le_self _ (mul_self_nonneg _)).trans
      ((prediction_square hf bf hs i (S.live n ω i) (ω.2 i).1).trans ?_)
    rw [sq,mul_assoc]
    refine (mul_le_mul_of_nonneg_left h (show 0 ≤ remainingWeight n (i+1) from
      exp_nonneg _)).trans ?_
    exact (mul_le_mul_of_nonneg_right (remainingWeight_succ_le_width n i) hY).trans_eq (by ring)
  refine (Finset.sum_le_sum (s := Finset.range k) fun i _ => hV i).trans ?_
  rw [← Finset.sum_mul,sum_eventWeight]
  exact mul_le_of_le_one_left (mul_nonneg hN.le hY) (sub_le_self _ (exp_nonneg _))

end ParticleReview.Shrinking.High
