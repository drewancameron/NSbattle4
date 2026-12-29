module

public import ParticleLateSmallNoiseRank
public import ParticleLateSmallKernelRank

/-! # Discounted birth variances for marks on a small cut

A squared test supported in the cut is dominated by its rank
indicator. A single discount converts the expected live contribution
to an expected completed rank total. The other discount is summable.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {a C : ℝ} {f : Point d → ℝ}

private theorem discounted_prediction (ha : a ∈ Icc (0:ℝ) 1) (hC : 0 ≤ C)
    (hc : ∀ q x, replacementTest M q (rankMark M a) x ≤ rankMark M a x + C * a)
    (n i : ℕ) (ω : Noise M.toSamplerData n) :
    let S := RefreshSchedule.gaussian M
    let g := rankMark M a
    remainingWeight n (i+1) * survivorRefreshMean M S.moves (S.live n ω i) (ω.2 i).1 g ≤
      gridTotal S g n ω i + (2 / population n + C*a) := by
  intro S g
  let P := survivorRefreshMean M S.moves (S.live n ω i) (ω.2 i).1 g
  let L := S.liveMean n ω i g
  let e := 2 / population n + C*a
  have hn : 0 ≤ L := div_nonneg
    (Finset.sum_nonneg fun _ _ => rankMark_nonneg ..) (by positivity)
  have hv : remainingWeight n (i+1) ≤ remainingWeight n i :=
    (sub_nonneg.mp (eventWeight_succ_pos n i).le)
  have hb : remainingWeight n (i+1) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (by positivity))
  have he : 0 ≤ e := add_nonneg (by unfold population; positivity) (mul_nonneg hC ha.1)
  have hp : P ≤ L + e := sub_le_iff_le_add'.mp (rank_prediction_le hc n i ω)
  refine (mul_le_mul_of_nonneg_left hp (show 0 ≤ remainingWeight n (i+1) from
    Real.exp_nonneg _)).trans ?_
  rw [mul_add]
  refine add_le_add ((mul_le_mul_of_nonneg_right hv hn).trans ?_)
    (mul_le_of_le_one_left he hb)
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ =>
    mul_nonneg (eventWeight_succ_pos n j).le (rankMark_nonneg ..))

private theorem prediction_integral (S : RefreshSchedule M) (n i : ℕ) {B : ℝ}
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B) :
    (∫ ω, survivorRefreshMean M S.moves (S.live n ω i) (ω.2 i).1 f
      ∂runLaw M.toSamplerData n) =
      ∫ ω, f (S.birth n ω (i+1)) ∂runLaw M.toSamplerData n := by
  have h := (deletionSigma_le_completed_succ M.toSamplerData n i).trans
    ((completedFiltration M.toSamplerData n).le _)
  exact (integral_congr_ae (S.condExp_birth n i f hf ⟨B,bf⟩)).symm.trans
    (integral_condExp h)

private theorem rank_birth_mean (ha : a ∈ Icc (0:ℝ) 1) (hC : 0 ≤ C)
    (hc : ∀ q x, replacementTest M q (rankMark M a) x ≤ rankMark M a x + C * a)
    (n i : ℕ) :
    let S := RefreshSchedule.gaussian M
    remainingWeight n (i+1) * (∫ ω, rankMark M a (S.birth n ω (i+1))
      ∂runLaw M.toSamplerData n) ≤
      (2*C+7) * (a + 1 / population n) := by
  intro S
  have hm := rankMark_measurable M a
  have hb := rankMark_bound M a
  have hp := (S.borelBirthLaw n i _ hm ⟨_,hb⟩).2.2.1
  have ht := rank_grid_integrable S a n i
  rw [← prediction_integral S n i hm hb,← integral_const_mul]
  refine (integral_mono (hp.const_mul _) (ht.add (integrable_const _))
    (discounted_prediction ha hC hc n i)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add ht (integrable_const _),integral_const,probReal_univ,one_smul]
  apply (add_le_add (rank_grid_mean_le ha hC hc n i) le_rfl).trans
  have hN : 0 < population n := by unfold population; positivity
  have ha' := ha.1
  field_simp
  nlinarith only [hC,mul_nonneg ha' hN.le]

theorem small_birth_cov (ha : a ∈ Icc (0:ℝ) 1) (hC : 0 ≤ C)
    (hc : ∀ q x, replacementTest M q (rankMark M a) x ≤ rankMark M a x + C * a)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    (hs : ∀ x, a ≤ M.mass x → f x = 0) (n i : ℕ) :
    let S := RefreshSchedule.gaussian M
    let g := fun x => r (((i+1:ℕ):ℝ) / population n) * f x
    (∫ ω, S.birthPredictableCov n i g g ω ∂runLaw M.toSamplerData n) ≤
      eventWeight n (i+1) * (population n * ((2*C+7) * (a + 1 / population n))) := by
  intro S g
  let v := remainingWeight n (i+1)
  have hv : 0 < v := Real.exp_pos _
  have hg : Measurable g := hf.const_mul _
  have bg (x) : |g x| ≤ v := by
    have he : g x = v * f x := by unfold g v; rw [r,remainingWeight,population,neg_div]
    rw [he,abs_mul,abs_of_pos hv]
    exact mul_le_of_le_one_right hv.le (bf x)
  have hgg : Measurable (g*g) := hg.mul hg
  have bgg (x) : |(g*g) x| ≤ v^2 := by
    rw [Pi.mul_apply,abs_mul,sq]
    exact mul_self_le_mul_self (abs_nonneg _) (bg x)
  have hi : Integrable (S.birthPredictableCov n i g g) (runLaw M.toSamplerData n) :=
    integrable_condExp.congr (S.condExp_birthInnovation_mul n i g g hg hg ⟨_,bg⟩ ⟨_,bg⟩)
  have hp := S.borelBirthLaw n i _ hgg ⟨_,bgg⟩
  refine (integral_mono hi hp.2.2.1 fun _ => sub_le_self _ (mul_self_nonneg _)).trans ?_
  rw [prediction_integral S n i hgg bgg]
  have hq := (S.borelBirthLaw n i _ (rankMark_measurable M a) ⟨1,rankMark_bound M a⟩).2.1
  have he (x : Point d) : (g*g) x ≤ v^2 * rankMark M a x := by
    rcases lt_or_ge (M.mass x) a with h|h
    · rw [show rankMark M a x = 1 from ite_eq_left h,mul_one]
      exact (le_abs_self _).trans (bgg x)
    simp [g,hs x h,rankMark,cutTest,h.not_gt]
  refine (integral_mono hp.2.1 (hq.const_mul (v^2)) (fun ω => he _)).trans ?_
  rw [integral_const_mul,sq,mul_assoc]
  have ha0 := ha.1
  have hN : 0 < population n := by unfold population; positivity
  exact ((mul_le_mul_of_nonneg_left (rank_birth_mean ha hC hc n i) hv.le).trans
    (mul_le_mul_of_nonneg_right (remainingWeight_succ_le_width n i)
      (by positivity))).trans_eq (by ring)

end ParticleReview.Shrinking
