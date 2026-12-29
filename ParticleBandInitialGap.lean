module

public import ParticleBandFluctuation
import ParticleDrivingSplit

/-! # Initial fluctuations between two strict rank cuts

Both counts use the same initial labels. Their difference is a signed
indicator of the intervening strip, whose prior mass controls the variance. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private theorem rank_gap_mean {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    (∫ y, rankMark M a y - rankMark M b y ∂M.prior) = a - b := by
  have hi (c : ℝ) : Integrable (rankMark M c) M.prior :=
    .of_bound (rankMark_measurable M c).aestronglyMeasurable 1 (ae_of_all _ (rankMark_bound M c))
  rw [integral_sub (hi a) (hi b),integral_rankMark M ha,integral_rankMark M hb]

theorem band_rank_gap_square {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    (∫ y, (rankMark M a y - rankMark M b y)^2 ∂M.prior) = |a-b| := by
  have he (u v : ℝ) (h : v ≤ u) (y : Point d) :
      (rankMark M u y - rankMark M v y)^2 = rankMark M u y - rankMark M v y := by
    unfold rankMark cutTest
    by_cases hy : M.mass y < v
    · simp [hy,hy.trans_le h]
    · rw [ite_eq_right hy]
      split <;> norm_num
  rcases le_total b a with h|h
  · simp_rw [he a b h,rank_gap_mean M ha hb,abs_of_nonneg (sub_nonneg.mpr h)]
  · simp_rw [sub_sq_comm (rankMark M a _) (rankMark M b _),he b a h,
      rank_gap_mean M hb ha,abs_sub_comm a b,abs_of_nonneg (sub_nonneg.mpr h)]

variable (x : Point d) (n : ℕ)

theorem band_initial_gap_integrable (a b : ℝ) :
    Integrable (fun ω => (-bandResponse M x 0 *
      (∑ j : Label n, ((rankMark M a (ω.1 j) - a) - (rankMark M b (ω.1 j) - b))))^2)
      (runLaw M.toSamplerData n) := by
  have hi (c : ℝ) (j : Label n) : MemLp (fun ω => rankMark M c (ω.1 j) - c) 2
      (runLaw M.toSamplerData n) := by
    refine MemLp.sub ?_ (memLp_const _)
    exact .of_bound ((rankMark_measurable M c).comp
      ((measurable_pi_apply j).comp measurable_fst)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => rankMark_bound M c (ω.1 j))
  exact ((memLp_finsetSum Finset.univ fun j _ => (hi a j).sub (hi b j)).const_mul
    (-bandResponse M x 0)).integrable_sq

theorem band_initial_gap {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    (∫ ω, (-bandResponse M x 0 *
      (∑ j : Label n, ((rankMark M a (ω.1 j) - a) - (rankMark M b (ω.1 j) - b))))^2
      ∂runLaw M.toSamplerData n) ≤ population n * |a-b| := by
  let f := fun y => rankMark M a y - rankMark M b y
  have hf : Measurable f := (rankMark_measurable M a).sub (rankMark_measurable M b)
  have bf (y) : |f y| ≤ 1 + 1 :=
    (abs_sub ..).trans (add_le_add (rankMark_bound M a y) (rankMark_bound M b y))
  have hN : 0 < population n := by unfold population; positivity
  have he (ω : Noise M.toSamplerData n) :
      (∑ j : Label n, ((rankMark M a (ω.1 j) - a) - (rankMark M b (ω.1 j) - b))) =
        sqrt (population n) * initialTerm M f n ω := by
    rw [initialTerm,← mul_assoc,mul_self_sqrt hN.le,show (∫ y, f y ∂M.prior) = a-b from
      rank_gap_mean M ha hb]
    change _ = population n * ((∑ j : Label n, f (ω.1 j)) / population n - (a-b))
    rw [mul_sub,mul_div_cancel₀ _ hN.ne']
    simp only [f,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Label,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat,population]
    ring
  have hv : (∫ ω, (initialTerm M f n ω)^2 ∂runLaw M.toSamplerData n) ≤ |a-b| := by
    simp_rw [sq,initialTerm_product M hf hf bf bf n,testCov]
    exact (sub_le_self _ (mul_self_nonneg _)).trans_eq (by
      simpa only [sq,f] using band_rank_gap_square M ha hb)
  simp_rw [he,mul_pow,neg_sq,bandResponse_zero_sq,sq_sqrt hN.le]
  rw [integral_const_mul,integral_const_mul]
  exact (mul_le_of_le_one_left (mul_nonneg hN.le (integral_nonneg fun _ => sq_nonneg _))
    (rareDecay_mem_Ioc M x 0).2).trans (mul_le_mul_of_nonneg_left hv hN.le)

end ParticleReview.Shrinking
