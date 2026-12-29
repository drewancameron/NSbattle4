module

public import ParticleMeshBirthCount
import RefreshGaussianRows
import RefreshGaussian
import RefreshPredictionDrift
import StoppingMeasurability

/-! # Freezing the birth law at deterministic volume

Removing a victim outside the strict cut changes the average by order
one over population squared. If the entire cloud passes the cut early,
the count majorant is at least the population. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {a U : ℝ} {n k J : ℕ}

def meshPrediction (M : Model d) (a : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :=
  let S := RefreshSchedule.gaussian M
  survivorRefreshMean M S.moves (S.live n ω k) (ω.2 k).1 (rankMark M (a / population n))

def meshFrozen (M : Model d) (a : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :=
  (RefreshSchedule.gaussian M).liveMean n ω k
    (replacementTest M (remainingWeight n k) (rankMark M (a / population n)))

private theorem remove_one (ω : Noise M.toSamplerData n)
    (hU : 0 ≤ U)
    (hq : a/population n ≤ (RefreshSchedule.gaussian M).currentMass n ω k)
    (hc : population n * (RefreshSchedule.gaussian M).liveMean n ω k
      (rankMark M (a/population n)) ≤ U)
    (hp : ∀ q x, |replacementTest M q (rankMark M (a/population n)) x| ≤
      rankMark M (a/population n) x + U/population n) :
    let S := RefreshSchedule.gaussian M
    let g := replacementTest M (S.currentMass n ω k) (rankMark M (a/population n))
    |meshPrediction M a n ω k - S.liveMean n ω k g| ≤ 6*U/population n^2 := by
  intro S g
  let N := population n
  let L := S.liveMean n ω k g
  let z := S.deleted n ω (k+1)
  let f := rankMark M (a/N)
  have hn : 0 < N := by unfold N population; positivity
  have hf : f z = 0 := by
    have h : a/N ≤ M.mass z := by unfold z; rw [S.mass_deleted_succ]; exact hq
    exact ite_eq_right h.not_gt
  have hz : |g z| ≤ U/N := (hp _ z).trans_eq (by change f z + _ = _; rw [hf,zero_add])
  have hL : |L| ≤ 2*U/N := by
    have hh : |L| ≤ S.liveMean n ω k f + U/N := by
      unfold L RefreshSchedule.liveMean
      rw [abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+2)]
      apply (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs ..).trans
        (Finset.sum_le_sum fun i _ => hp (S.currentMass n ω k) (S.live n ω k i))) hn.le).trans_eq
      rw [Finset.sum_add_distrib,add_div,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      simp only [f,N,population,Label,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat,
        mul_div_cancel_left₀ _ (by positivity : (n:ℝ)+2 ≠ 0)]
    have h : S.liveMean n ω k f ≤ U/N := (le_div_iff₀' hn).mpr hc
    rw [mul_div_assoc]
    linarith only [hh,h]
  have he : meshPrediction M a n ω k = (N * L - g z)/((n:ℝ)+1) := by
    have h := S.survivorRefreshMean_eq_liveMean_sub_deleted n ω k f
    dsimp only at h
    rw [show S.moves = _ from RefreshSchedule.gaussian_moves M,
      refreshProduct_gaussian_eq_replacementTest M _ _ (rankMark_measurable M _)
        (rankMark_bound M _)] at h
    dsimp only [meshPrediction]
    rw [RefreshSchedule.gaussian_moves]
    exact h
  change |meshPrediction M a n ω k - L| ≤ 6*U/N^2
  rw [he,show (N*L - g z)/((n:ℝ)+1)-L = (L-g z)/((n:ℝ)+1) by
      unfold N population; field_simp; ring,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
  have hb : |L - g z| ≤ 3*U/N := (abs_sub ..).trans (by rw [mul_div_assoc] at hL ⊢; linarith only [hL,hz])
  apply (div_le_div_of_nonneg_right hb (by positivity : 0 ≤ (n:ℝ)+1)).trans
  apply le_trans (div_le_div_of_nonneg_left (by positivity : 0 ≤ 3*U/N)
    (by positivity : 0 < N/2) (by unfold N population; linarith : N/2 ≤ (n:ℝ)+1))
  exact le_of_eq (by field_simp; ring)

private theorem freeze_live (ω : Noise M.toSamplerData n)
    (hU : 1 ≤ U)
    (hg : (RefreshSchedule.gaussian M).scaledCurrentCutoffGrid n J ω ≤ U)
    {B : ℝ} (hB : 0 ≤ B)
    (hb : let S := RefreshSchedule.gaussian M
          sqrt (population n) * Peak.cutoffCost S (rankMark M (a/population n)) n
            (completed n J) ω ≤ B*(U/population n)*(2*S.scaledCurrentCutoffGrid n J ω+1)) :
    let S := RefreshSchedule.gaussian M
    (∑ i ∈ Finset.range (completed n J), |S.liveMean n ω i
      (replacementTest M (S.currentMass n ω i) (rankMark M (a/population n))) -
        meshFrozen M a n ω i|) ≤ (3*exp J*B)*U^2/sqrt (population n) := by
  intro S
  let N := population n
  let j := completed n J
  let f := rankMark M (a/N)
  let X := fun i => |S.liveMean n ω i (replacementTest M (S.currentMass n ω i) f) -
    meshFrozen M a n ω i|
  have hn : 0 < N := by unfold N population; positivity
  have hu : 0 ≤ U := by linarith
  have hh : (∑ i ∈ Finset.range j, X i) ≤ exp J*N*Peak.cutoffCost S f n j ω := by
    unfold Peak.cutoffCost
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hw : exp (-(J:ℝ)) ≤ N * eventWeight n (i+1) := by
      rw [← remainingWeight_integer n J]
      exact (Small.weight_anti n (Finset.mem_range.mp hi)).trans (remainingWeight_succ_le_width n i)
    have hw' : 1 ≤ exp J*N*eventWeight n (i+1) := by
      rw [mul_assoc,← inv_mul_le_iff₀ (exp_pos _),mul_one,← exp_neg]
      exact hw
    rw [← mul_assoc]
    simp only [X,meshFrozen,RefreshSchedule.liveMean,Finset.sum_sub_distrib,sub_div]
    exact le_mul_of_one_le_left (abs_nonneg _) hw'
  apply hh.trans
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hn)).mpr
  rw [mul_assoc,mul_comm (Peak.cutoffCost ..)]
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ exp J*N)).trans
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (show 2*S.scaledCurrentCutoffGrid n J ω + 1 ≤ 3*U by linarith only [hg,hU])
      (by positivity : 0 ≤ B*(U/N))) (by positivity : 0 ≤ exp J*N))
  exact le_of_eq (by field_simp)


private theorem freeze_path (M : Model d) (ha : 0 ≤ a) (J : ℕ) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ {n} {ω : Noise M.toSamplerData n} {U : ℝ},
      a/population n ≤ exp (-(J:ℝ)) → D ≤ U →
      (RefreshSchedule.gaussian M).scaledCurrentCutoffGrid n J ω ≤ U →
      (∀ k ≤ completed n J, population n * (RefreshSchedule.gaussian M).liveMean n ω k
        (rankMark M (a/population n)) ≤ U) →
      (∑ k ∈ Finset.range (completed n J),
        |meshPrediction M a n ω k - meshFrozen M a n ω k|) ≤ C*U^2/sqrt (population n) := by
  let S := RefreshSchedule.gaussian M
  obtain ⟨B,hB,hb⟩ := Peak.cutoff_cost_bound S (show 0 ≤ (J:ℝ) by positivity)
  obtain ⟨K,hK,hk⟩ := gaussian_rank_proposal M
  refine ⟨6*J+3*exp J*B,1+a+M.T*K*a,by positivity,by positivity,?_⟩
  intro n ω U hv hD hg hc
  let N := population n
  let j := completed n J
  let f := rankMark M (a/N)
  have hn : 0 < N := by unfold N population; positivity
  have hN : 1 ≤ N := by unfold N population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr : sqrt N ≤ N := Real.sqrt_le_self_iff.mpr (Or.inr hN)
  have hK' : 0 ≤ M.T*K*a := by positivity
  have hu : 1 ≤ U := by linarith
  have hu' : 0 ≤ U := zero_le_one.trans hu
  have hj : (j:ℝ) ≤ N*J := Nat.floor_le (by positivity)
  have hj' : (j:ℝ) * (6*U/N^2) ≤ 6*J*U^2/sqrt N := by
    apply (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 6*U/N^2)).trans
    rw [show N*J*(6*U/N^2) = 6*J*U/N by field_simp]
    have hh : U ≤ U^2 := by nlinarith
    gcongr
  have h : a/N ∈ Icc (0:ℝ) 1 := ⟨by positivity,hv.trans
    (Real.exp_le_one_iff.mpr (by simp))⟩
  rcases le_or_gt (a/N) (S.currentMass n ω j) with hq|hq
  · have hp (q x) : |replacementTest M q f x| ≤ f x + U/N := by
      apply (inner_walk_bound (hk _ h) (rankMark_bound M _) (fun _ hx => ite_eq_right hx.not_gt)
        M.T q x).trans
      exact add_le_add le_rfl (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith only [ha,hD]) hn.le)
    have hcost := hb (le_refl j) h
      (div_le_div_of_nonneg_right (by linarith : a ≤ U) hn.le)
      (by unfold j; rw [remainingWeight_integer]; exact hv) hq
      ((le_div_iff₀' hn).mpr (hc j le_rfl)) (rankMark_measurable M _)
      (rankMark_bound M _) (fun _ hx => ite_eq_right hx.not_gt)
    have hl := freeze_live ω hu hg hB hcost
    rw [add_mul,add_div]
    apply le_trans _ (add_le_add hj' hl)
    rw [show (j:ℝ)*(6*U/N^2) = ∑ _i ∈ Finset.range j, 6*U/N^2 by simp,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i ≤ j := (Finset.mem_range.mp hi).le
    exact (abs_sub_le _ _ _).trans (add_le_add (remove_one ω hu'
      (hq.trans (S.antitone_currentMass n ω hi')) (hc i hi') hp) le_rfl)
  have he : S.liveMean n ω j f = 1 := by
    have ho (i) : f (S.live n ω j i) = 1 :=
      ite_eq_left ((S.mass_live_le_currentMass n ω j i).trans_lt hq)
    simp [RefreshSchedule.liveMean,ho,Label,show (n:ℝ)+2 ≠ 0 by positivity]
  have hNU : N ≤ U := by
    have hh : N * S.liveMean n ω j f ≤ U := hc j le_rfl
    rwa [he,mul_one] at hh
  have he' (k : ℕ) (_ : k ∈ Finset.range j) :
      |meshPrediction M a n ω k - meshFrozen M a n ω k| ≤ 2 :=
    (abs_sub ..).trans ((add_le_add (S.abs_survivorRefreshMean_le _ _ (rankMark_bound M _))
      (abs_liveMean S (abs_iterate_attemptTest_le M _ M.T (rankMark_bound M _)) n ω k)).trans
        (by norm_num))
  apply (Finset.sum_le_sum he').trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,le_div_iff₀ (Real.sqrt_pos.mpr hn)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hj zero_le_two) hr (by positivity)
    (by positivity)).trans
  calc
    _ = 2*J*N^2 := by ring
    _ ≤ (6*J+3*exp J*B)*U^2 := mul_le_mul
      (by linarith [show 0 ≤ 3*exp J*B by positivity, Nat.cast_nonneg (α := ℝ) J])
      (pow_le_pow_left₀ hn.le hNU 2) (by positivity) (by positivity)

theorem meshFrozen_integrable (M : Model d) (a : ℝ) (n k : ℕ) :
    Integrable (fun ω => meshFrozen M a n ω k) (runLaw M.toSamplerData n) := by
  have h : Measurable (fun ω => meshFrozen M a n ω k) := by
    simp only [meshFrozen,RefreshSchedule.gaussian_liveMean]
    exact measurable_liveMean _ _ _ (measurable_iterate_attemptTest M _ M.T
      (rankMark_measurable M _))
  exact .of_bound h.aestronglyMeasurable 1 (ae_of_all _ fun ω => abs_liveMean
    (.gaussian M) (abs_iterate_attemptTest_le M _ M.T (rankMark_bound M _)) n ω k)

theorem meshPrediction_integrable (M : Model d) (a : ℝ) (n k : ℕ) :
    Integrable (fun ω => meshPrediction M a n ω k) (runLaw M.toSamplerData n) :=
  ((RefreshSchedule.gaussian M).borelBirthLaw n k _ (rankMark_measurable M _)
    ⟨1,rankMark_bound M _⟩).2.2.1

/-- The sum of the absolute prediction errors from freezing and removing
one label is of order one over the square root of the population. -/
theorem mesh_freeze_bound (M : Model d) (ha : 0 ≤ a) (J : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, a/population n ≤ exp (-(J:ℝ)) →
      (∑ k ∈ Finset.range (completed n J), ∫ ω,
        |meshPrediction M a n ω k - meshFrozen M a n ω k| ∂runLaw M.toSamplerData n) ≤
          B/sqrt (population n) := by
  let S := RefreshSchedule.gaussian M
  obtain ⟨C,D,hC,hD,hpath⟩ := freeze_path M ha J
  obtain ⟨E,hE,he⟩ := meshCount_majorant M ha J
  obtain ⟨G,hG,hg⟩ := S.scaledCurrentCutoff_moments_order (RefreshSchedule.gaussian_reversible M)
    2 (by decide) (show 0 ≤ (J:ℝ) by positivity)
  refine ⟨C*(D+G+E)^2,by positivity,?_⟩
  intro n hv
  let μ := runLaw M.toSamplerData n
  have hn : 0 < population n := by unfold population; positivity
  have han : a ≤ population n := (div_le_one hn).mp (hv.trans (exp_le_one_iff.mpr (by simp)))
  obtain ⟨V,hV,hv',hv''⟩ := he n han
  have hgrid : L2Cap μ (S.scaledCurrentCutoffGrid n J) G := by
    have hw := (hg n).2.2
    norm_num only [Nat.cast_ofNat] at hw
    exact ⟨_,hw.1,hw.2,fun _ => le_rfl⟩
  obtain ⟨U,hU,hu,hle⟩ := ((L2Cap.const μ hD).add hgrid).add (L2Cap.of_norm hV hv')
  have heq : (lpNorm U 2 μ)^2 = ∫ ω, (U ω)^2 ∂μ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hU.aestronglyMeasurable]
    norm_num [← Real.sqrt_eq_rpow,← one_div,Real.norm_eq_abs,
      Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg (U ω))]
  have hi (i : ℕ) (_ : i ∈ Finset.range (completed n J)) :
      Integrable (fun ω => |meshPrediction M a n ω i - meshFrozen M a n ω i|) μ :=
    ((meshPrediction_integrable M a n i).sub (meshFrozen_integrable M a n i)).abs
  rw [← integral_finsetSum _ hi]
  apply le_trans (b := ∫ ω, C*(U ω)^2/sqrt (population n) ∂μ)
  · apply integral_mono_of_nonneg (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      ((hU.integrable_sq.const_mul C).div_const _)
    refine ae_of_all _ fun ω => ?_
    have hg' := S.scaledCurrentCutoffGrid_nonneg n J ω
    have h := hle ω
    apply hpath hv (by linarith [abs_nonneg (V ω)]) (by linarith [abs_nonneg (V ω)])
    intro k hk
    exact ((hv'' ω k hk).trans (le_abs_self _)).trans (by linarith)
  rw [integral_div,integral_const_mul,← heq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ lpNorm_nonneg hu 2) hC) (sqrt_nonneg _)

end ParticleReview.Shrinking
