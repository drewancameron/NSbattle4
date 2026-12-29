module

public import ParticleModeratePeakFrozen
public import ParticleLateSmallNoise
import all ParticleLateVariation
import RefreshGaussian
import RefreshGaussianRows
import RefreshPredictionDrift
import BirthSourceMoments

/-! # A fixed-prefix recursion for inner totals

Bound the initial second moment on the inner mass scale. The path
recursion separates the discounted noise, the integrated cutoff cost
and the error from the frozen move.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling Real
namespace ParticleReview.Shrinking.Peak
open ParticleReview.Shrinking.Small
variable {d : ℕ} {M : Model d} {a : ℝ} {f : Point d → ℝ} {n j : ℕ}

theorem initial (n : ℕ) (ha : a ∈ Icc (0:ℝ) 1) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ 1) (hs : ∀ x, a ≤ M.mass x → f x = 0) :
    L2Cap (runLaw M.toSamplerData n) (fun ω =>
      sqrt (population n) * |gridTotal (.gaussian M) f n ω 0 - ∫ x, f x ∂M.prior|) (sqrt a) := by
  let S := RefreshSchedule.gaussian M
  let m := ∫ x, f x ∂M.prior
  let X ω := sqrt (population n) * (gridTotal S f n ω 0 - m)
  have hm : Measurable X := ((measurable_gridTotal S hf n 0).sub_const _).const_mul _
  have hi : MemLp X 2 (runLaw M.toSamplerData n) := by
    refine MemLp.of_bound hm.aestronglyMeasurable (sqrt (population n) * (1+|m|)) ?_
    refine ae_of_all _ fun ω => ?_
    unfold X
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans
      (add_le_add (abs_gridTotal S bf n ω 0) le_rfl)) (sqrt_nonneg _)
  have hh := integral_initial_source_sq M.toSamplerData n hf
    (MemLp.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ bf))
  have hsq (x) : f x ^ 2 ≤ rankMark M a x := by
    unfold rankMark cutTest
    split
    · simpa using pow_le_pow_left₀ (abs_nonneg _) (bf x) 2
    · rename_i hx
      simp [hs x (le_of_not_gt hx)]
  have hle : (∫ x, f x ^ 2 ∂M.prior) ≤ a :=
    (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (Integrable.of_bound (rankMark_measurable M a).aestronglyMeasurable _
        (ae_of_all _ (rankMark_bound M a))) (ae_of_all _ hsq)).trans_eq (integral_rankMark M ha)
  have hl : lpNorm X 2 (runLaw M.toSamplerData n) ≤ sqrt a := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [lpNorm_two_sq_eq_integral_sq _ hm,Real.sq_sqrt ha.1]
    simpa only [X,m,gridTotal_zero] using hh.1.le.trans (hh.2.trans hle)
  apply (L2Cap.of_norm hi hl).upper
  intro ω
  unfold X
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]

private theorem gap (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    (n i : ℕ) (ω : Noise M.toSamplerData n) :
    let S := RefreshSchedule.gaussian M
    let v := remainingWeight n i
    |predictiveGap S f n ω i| ≤
      2 / population n + |S.liveMean n ω i (fun x => replacementTest M
        (S.currentMass n ω i) f x - replacementTest M v f x)| +
      |S.liveMean n ω i (moveMark M f v)| := by
  intro S v
  let q := S.currentMass n ω i
  let P := survivorRefreshMean M S.moves (S.live n ω i) (ω.2 i).1 f
  let L := S.liveMean n ω i
  have hP : |P - L (replacementTest M q f)| ≤ 2 / population n := by
    have ht := S.abs_survivorRefreshMean_sub_liveProduct n ω i bf
    rw [mul_one,show refreshProduct M S.moves q f = replacementTest M q f by
      rw [show S.moves = _ from RefreshSchedule.gaussian_moves M,
        refreshProduct_gaussian_eq_replacementTest M _ _ hf bf]] at ht
    exact ht
  have hL (u w : Point d → ℝ) : L (fun x => u x - w x) = L u - L w := by
    simp only [L,RefreshSchedule.liveMean,Finset.sum_sub_distrib,sub_div]
  change |P - L f| ≤ 2 / population n + |L (fun x =>
    replacementTest M q f x - replacementTest M v f x)| +
      |L (fun x => replacementTest M v f x - f x)|
  rw [hL,hL]
  exact (abs_sub_le _ (L (replacementTest M v f)) _).trans
    (add_le_add ((abs_sub_le _ (L (replacementTest M q f)) _).trans (add_le_add hP le_rfl)) le_rfl)

def frozenCost (M : Model d) (f : Point d → ℝ) (n i : ℕ) (ω : Noise M.toSamplerData n) :=
  sqrt (population n) * (eventWeight n (i+1) *
    |(RefreshSchedule.gaussian M).liveMean n ω i (moveMark M f (remainingWeight n i))|)

private theorem integrated (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    (ω : Noise M.toSamplerData n) (j : ℕ) :
    let S := RefreshSchedule.gaussian M
    let R := sqrt (population n)
    R * predictionCost S f n 0 j ω ≤
      2/R + R*cutoffCost S f n j ω + ∑ i ∈ Finset.range j, frozenCost M f n i ω := by
  intro S R
  have hn : 0 < population n := by unfold population; positivity
  have hw : (∑ i ∈ Finset.range j, eventWeight n (i+1)) ≤ 1 :=
    by rw [sum_eventWeight]; linarith only [show 0 < remainingWeight n j from Real.exp_pos _]
  have hl : R * ((∑ i ∈ Finset.range j, eventWeight n (i+1))*(2/population n)) ≤ 2/R := by
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hw)
      (sqrt_nonneg _)).trans_eq ?_
    unfold R
    field_simp
    rw [Real.sq_sqrt hn.le]
  unfold predictionCost
  rw [Nat.Ico_zero_eq_range]
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (gap hf bf n i ω) (eventWeight_succ_pos n i).le)
    (sqrt_nonneg _)).trans
  apply le_trans _ (add_le_add (add_le_add hl le_rfl) le_rfl)
  unfold cutoffCost frozenCost R
  simp only [mul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  exact le_rfl

theorem base_path (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    (ω : Noise M.toSamplerData n) {k : ℕ} (hk : k ≤ j) :
    let S := RefreshSchedule.gaussian M
    let R := sqrt (population n)
    let m := ∫ x, f x ∂M.prior
    R*|gridTotal S f n ω k-m| ≤
      R*|gridTotal S f n ω 0-m| + lateNoiseSup S f n 0 ω + 4/R +
      R*cutoffCost S f n j ω + ∑ i ∈ Finset.range j, frozenCost M f n i ω := by
  intro S R m
  have h0 : 0 ≤ R := sqrt_nonneg _
  apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (gridTotal S f n ω 0) _) h0).trans
  rw [mul_add,← abs_of_nonneg h0,← abs_mul,abs_of_nonneg h0]
  change |sqrt (population n) * (gridTotal S f n ω k - gridTotal S f n ω 0)| + _ ≤ _
  rw [gridTotal_late S f n ω (Nat.zero_le k)]
  have hi := (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add (le_lateNoiseSup S bf n 0 k ω)
      ((prediction_le S ω 0 hk).trans (integrated hf bf ω j))))
    (abs_lateWidth_le S bf n ω (Nat.zero_le k)))
  simp only [remainingWeight,Nat.cast_zero,neg_zero,zero_div,exp_zero,mul_one] at hi
  unfold S R at *
  apply le_trans (add_le_add hi le_rfl)
  exact le_of_eq (by ring)

end ParticleReview.Shrinking.Peak
