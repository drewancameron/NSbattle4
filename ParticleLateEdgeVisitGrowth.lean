module

public import ParticleLateSmallKernelRank
public import ParticleG3TotalBound
import RefreshGaussianRows
import RefreshDomination

/-! # Growth after a delayed first visit

Each label in a strict rank cut can seed a copy with probability at most
one over the survivor count. Charge additional entries to Gaussian moves.
Shift the live fraction by the resulting bound on entry probability to
absorb the inhomogeneous term before iterating on a past event. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {a C : ℝ}

theorem rank_live_nonneg (S : RefreshSchedule M) (a : ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) (i : ℕ) :
    0 ≤ S.liveMean n ω i (rankMark M a) :=
  div_nonneg (Finset.sum_nonneg fun _ _ => rankMark_nonneg ..) (by positivity)

theorem rank_live_monotone (S : RefreshSchedule M) (a : ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) :
    Monotone (fun i => S.liveMean n ω i (rankMark M a)) := by
  apply monotone_nat_of_le_succ
  intro i
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (by unfold population; positivity : 0 < population n)
  rw [S.population_mul_liveMean_succ_sub]
  apply sub_nonneg.mpr
  have h := S.mass_birth_le_deleted n ω i
  by_cases hd : M.mass (S.deleted n ω (i+1)) < a
  · simp only [rankMark,cutTest,hd,h.trans_lt hd,ite_true,le_refl]
  · rw [show rankMark M a (S.deleted n ω (i+1)) = 0 from ite_eq_right hd]
    exact rankMark_nonneg ..

private theorem prediction_bound
    (hc : ∀ q x, replacementTest M q (rankMark M a) x ≤ rankMark M a x + C*a)
    (n i : ℕ) (ω : Noise M.toSamplerData n) :
    let S := RefreshSchedule.gaussian M
    let g := rankMark M a
    survivorRefreshMean M S.moves (S.live n ω i) (ω.2 i).1 g ≤
      population n * S.liveMean n ω i g / (n+1:ℝ) + C*a := by
  intro S g
  let q := M.mass (S.live n ω i (victimLabel S n i ω))
  have hp (x) : refreshProduct M S.moves q g x ≤ g x + C*a := by
    rw [show S.moves = _ from RefreshSchedule.gaussian_moves M,
      refreshProduct_gaussian_eq_replacementTest M _ _ (rankMark_measurable M a)
        (rankMark_bound M a)]
    exact hc q x
  have hu : survivorMean S n i ω g ≤ population n * S.liveMean n ω i g / (n+1:ℝ) := by
    rw [survivorMean_eq]
    exact div_le_div_of_nonneg_right (sub_le_self _ (rankMark_nonneg ..)) (by positivity)
  refine le_trans ?_ (add_le_add_left hu _)
  let v := victimLabel S n i ω
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ)
    fun j _ => hp (S.live n ω i (v.succAbove j))) (by positivity : 0 ≤ (n+1:ℝ))).trans_eq ?_
  rw [Finset.sum_add_distrib,add_div,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_div_cancel_left₀ _ (by positivity)]
  rfl

private theorem rank_live_step (hca : 0 ≤ C*a)
    (hc : ∀ q x, replacementTest M q (rankMark M a) x ≤ rankMark M a x + C*a)
    (n i : ℕ) (ω : Noise M.toSamplerData n) :
    let S := RefreshSchedule.gaussian M
    let g := rankMark M a
    S.liveMean n ω (i+1) g + C*a ≤
      Real.exp (1/(n+1:ℝ)) * (S.liveMean n ω i g + C*a) +
        S.birthInnovation n i g ω / population n := by
  intro S g
  have hN : 0 < population n := by unfold population; positivity
  let L := S.liveMean n ω i g
  have hL : 0 ≤ L := rank_live_nonneg S a n ω i
  have hh := prediction_bound hc n i ω
  have he : (population n * L / (n+1:ℝ) + C*a) / population n ≤
      (1 / (n+1:ℝ)) * (L + C*a) := by
    rw [add_div,mul_add,one_div,inv_mul_eq_div,inv_mul_eq_div,div_right_comm,
      mul_div_cancel_left₀ _ hN.ne']
    exact add_le_add_right (div_le_div_of_nonneg_left hca (by positivity)
      (by unfold population; linarith)) _
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (1 / (n+1:ℝ))) (add_nonneg hL hca)) _)
  apply le_of_mul_le_mul_left _ hN
  rw [mul_add (population n) _ (_ / population n),mul_div_cancel₀ _ hN.ne']
  rw [div_le_iff₀ hN] at he
  unfold RefreshSchedule.birthInnovation
  unfold L at he
  linarith only [he,hh,rankMark_nonneg M a (S.deleted n ω (i+1)),
    S.population_mul_liveMean_succ_sub n ω i g]

/-- On any past event where the strict cut is empty, the expected live
fraction at a later time is bounded by the Gaussian entry rate times
the maximal growth factor for a surviving family. -/
theorem rank_live_growth (hca : 0 ≤ C*a)
    (hc : ∀ q x, replacementTest M q (rankMark M a) x ≤ rankMark M a x + C*a)
    {n j k : ℕ} {E : Set (Noise M.toSamplerData n)}
    (hE : MeasurableSet[deletionSigma M.toSamplerData n j] E)
    (h0 : ∀ ω ∈ E, (RefreshSchedule.gaussian M).liveMean n ω j (rankMark M a) = 0)
    (hj : j ≤ k) :
    (∫ ω in E, (RefreshSchedule.gaussian M).liveMean n ω k (rankMark M a) + C*a
        ∂runLaw M.toSamplerData n) ≤ Real.exp (((k:ℝ)-j)/(n+1)) * (C*a) := by
  let S := RefreshSchedule.gaussian M
  let D := M.toSamplerData
  let μ := runLaw D n
  let g := rankMark M a
  let W i ω := S.liveMean n ω i g + C*a
  have hg := rankMark_measurable M a
  have bg := rankMark_bound M a
  have hm (i : ℕ) := (deletionSigma_le_completed_succ D n i).trans
    ((completedFiltration D n).le _)
  have hi (i : ℕ) : IntegrableOn (W i) E μ :=
    ((Integrable.of_bound (measurable_scheduled_liveMean S hg n i).aestronglyMeasurable
      1 (ae_of_all _ fun ω => abs_liveMean S bg n ω i)).add (integrable_const (C*a))).integrableOn
  change (∫ ω in E, W k ω ∂μ) ≤ _
  induction k, hj using Nat.le_induction with
  | base =>
    have he : EqOn (W j) (fun _ => C*a) E := fun ω hω => by
      change S.liveMean n ω j g + C*a = _
      rw [show S.liveMean n ω j g = 0 from h0 ω hω,zero_add]
    rw [setIntegral_congr_fun (hm j _ hE) he,setIntegral_const,smul_eq_mul,
      sub_self,zero_div,Real.exp_zero,one_mul]
    exact mul_le_of_le_one_left hca ((measureReal_mono (subset_univ E)).trans_eq probReal_univ)
  | succ i hji ih =>
    have hEi : MeasurableSet[deletionSigma D n i] E := by
      rcases hji.eq_or_lt with he|he
      · subst i; exact hE
      exact ((deletionSigma_le_completed_succ D n j).trans
        (((completedFiltration D n).mono he).trans (completed_le_deletionSigma D n i))) _ hE
    let X := S.birthInnovation n i g
    have hX : Integrable X μ := S.integrable_birthInnovation n i g hg ⟨1,bg⟩
    have hz : (∫ ω in E, X ω ∂μ) = 0 := by
      rw [← setIntegral_condExp (hm i) hX hEi, integral_congr_ae (ae_restrict_of_ae
        (S.condExp_birthInnovation_deletion n i g hg ⟨1,bg⟩))]
      simp
    let b := Real.exp (1 / (n+1:ℝ))
    have hb := (hi i).const_mul b
    have hx := (hX.div_const (population n)).integrableOn (s := E)
    refine (integral_mono (hi (i+1)) (hb.add hx) (rank_live_step hca hc n i)).trans ?_
    change (∫ ω in E, b * W i ω + X ω / population n ∂μ) ≤ _
    rw [integral_add hb hx,integral_const_mul,integral_div,hz,zero_div,add_zero]
    refine (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc,← Real.exp_add,Nat.cast_succ]
    congr 2
    ring

end ParticleReview.Shrinking
