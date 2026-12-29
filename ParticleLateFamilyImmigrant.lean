module

public import ParticleLateFamilyStep
import RefreshGaussian
import RefreshGaussianRows

/-! # Descendants of late arrivals in a rare Gaussian cut

At a deterministic event j, select all founders with no record in
the strict cut. Count all their visits up to k, including visits that
are no longer live. At each birth the selected survivors already inside
can contribute copies, and one uniform proposal bound covers the rest.
The historical count bounds this first contribution. The second uses
only the current survivor count. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {a b : ℝ} {n j k : ℕ}

namespace Founder
variable (S : RefreshSchedule M) {g : Point d → ℝ}

private theorem predict_weighted (hg : 0 ≤ g) (hb : 0 ≤ b)
    (hc : ∀ q x, refreshProduct M S.moves q g x ≤ g x + b)
    (n k : ℕ) (ω : Noise M.toSamplerData n) (W : Label n → ℝ)
    (hw : ∀ i, W i ∈ Icc (0:ℝ) 1) :
    familyCrossMean S n k ω W g ≤
      (∑ i, W i * familyRecord S n k i ω g) / (n+1:ℝ) + b := by
  let v := victimLabel S n k ω
  let q := M.mass (S.live n ω k v)
  let x := fun l => S.live n ω k (v.succAbove l)
  let w := fun l => W (survivorFamily S n k ω l)
  have he : (∑ l, w l * g (x l)) = ∑ i, W i * familySurvivor S n k i ω g := by
    simp only [familySurvivor,Finset.mul_sum]
    rw [Finset.sum_comm (γ := Label n)]
    simp [w,x,v,mul_ite,ite_mul]
  have hs (i) : familySurvivor S n k i ω g ≤ familyRecord S n k i ω g := by
    refine le_trans ?_ (record_live S hg n k i ω)
    rw [familyLive_eq]
    exact le_add_of_nonneg_left (mul_nonneg (by split <;> norm_num) (hg _))
  have hu (l) : w l * refreshProduct M S.moves q g (x l) ≤ w l * g (x l) + b := by
    refine (mul_le_mul_of_nonneg_left (hc q (x l)) (hw _).1).trans ?_
    rw [mul_add]
    exact add_le_add_right (mul_le_of_le_one_left hb (hw _).2) _
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ) fun l _ => hu l)
    (by positivity : 0 ≤ (n+1:ℝ))).trans ?_
  rw [Finset.sum_add_distrib,he,add_div,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_div_cancel_left₀ _ (by positivity)]
  exact add_le_add_left (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hs i) (hw i).1) (by positivity)) _

private def weight (g : Point d → ℝ) (n j : ℕ) (i : Label n)
    (ω : Noise M.toSamplerData n) : ℝ :=
  if familyRecord S n j i ω g = 0 then 1 else 0

private def count (g : Point d → ℝ) (n j k : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  ∑ i, weight S g n j i ω * familyRecord S n k i ω g

private theorem weight_bounds (g : Point d → ℝ) (n j : ℕ) (i : Label n)
    (ω : Noise M.toSamplerData n) : weight S g n j i ω ∈ Icc (0:ℝ) 1 := by
  unfold weight
  split <;> simp

private theorem weight_meas (hg : Measurable g) (n j : ℕ) (i : Label n) :
    Measurable[completedFiltration M.toSamplerData n j] (weight S g n j i) :=
  Measurable.ite (measurableSet_eq_fun (measurable_familyRecord S n j i hg) measurable_const)
    measurable_const measurable_const

private theorem count_nonneg (hg : 0 ≤ g) (n j k : ℕ)
    (ω : Noise M.toSamplerData n) : 0 ≤ count S g n j k ω :=
  Finset.sum_nonneg fun i _ => mul_nonneg (weight_bounds S g n j i ω).1
    (record_nonneg S hg n k i ω)

private theorem count_integrable (hm : Measurable g) (bg : ∀ x, |g x| ≤ 1) (n j k : ℕ) :
    Integrable (count S g n j k) (runLaw M.toSamplerData n) := by
  apply integrable_finsetSum
  intro i _
  exact ((memLp_record S hm bg n k i).integrable (by norm_num)).bdd_mul
    (((weight_meas S hm n j i).mono ((completedFiltration M.toSamplerData n).le _) le_rfl).aestronglyMeasurable)
    (ae_of_all _ fun ω => (Real.norm_of_nonneg (weight_bounds S g n j i ω).1).le.trans
      (weight_bounds S g n j i ω).2)

private theorem count_step (hg : 0 ≤ g) (hm : Measurable g) (bg : ∀ x, |g x| ≤ 1)
    (hb : 0 ≤ b) (hc : ∀ q x, refreshProduct M S.moves q g x ≤ g x + b)
    (n : ℕ) (hj : j ≤ k) :
    let μ := runLaw M.toSamplerData n
    let X := count S g n j
    (∫ ω, X (k+1) ω ∂μ) ≤ (1 + 1 / (n+1:ℝ)) * (∫ ω, X k ω ∂μ) + b := by
  intro μ X
  let W := weight S g n j
  let U := fun ω => familyCrossError S n k ω (fun i => W i ω) g
  have hw (i) : Measurable[deletionSigma M.toSamplerData n k] (W i) :=
    (weight_meas S hm n j i).mono (((completedFiltration M.toSamplerData n).mono hj).trans
      (completed_le_deletionSigma M.toSamplerData n k)) le_rfl
  have bw (i ω) : |W i ω| ≤ 1 * familyRecordCount S n k i ω := by
    rw [one_mul,abs_of_nonneg (weight_bounds S g n j i ω).1]
    exact (weight_bounds S g n j i ω).2.trans (familyRecordCount_bounds S n k i ω).1
  have hi : Integrable U μ :=
    (memLp_familyCrossError S n k zero_le_one hw bw hm bg).integrable (by norm_num)
  have hz : (∫ ω, U ω ∂μ) = 0 := by
    simpa only [one_mul] using integral_mul_familyCrossError_eq_zero S n k zero_le_one
      hw bw hm bg (Y := fun _ => 1) measurable_const (memLp_const _)
  let p := 1 + 1 / (n+1:ℝ)
  have hX : Integrable (fun ω => p * X k ω) μ := (count_integrable S hm bg n j k).const_mul p
  have hY : Integrable (fun ω => p * X k ω + b) μ := hX.add (integrable_const _)
  apply le_trans (b := ∫ ω, p * X k ω + b + U ω ∂μ)
  · apply integral_mono (count_integrable S hm bg n j (k+1)) (hY.add hi)
    intro ω
    let w := fun i => W i ω
    have h := predict_weighted S hg hb hc n k ω w (fun i => weight_bounds S g n j i ω)
    have he : X (k+1) ω = X k ω + w (family S n ω k (parentLabel S n k ω)) *
        g (S.birth n ω (k+1)) := by
      simp only [X,count,familyRecord_succ,mul_add,Finset.sum_add_distrib]
      simp [familyIncrement,ite_mul,mul_ite,w,W]
    change familyCrossMean S n k ω w g ≤ X k ω / (n+1:ℝ) + b at h
    change X (k+1) ω ≤ _
    rw [he]
    change _ ≤ p * X k ω + b + (w (family S n ω k (parentLabel S n k ω)) *
      g (S.birth n ω (k+1)) - familyCrossMean S n k ω w g)
    unfold p
    rw [div_eq_inv_mul] at h
    rw [one_div]
    linarith only [h]
  · rw [integral_add hY hi,integral_add hX (integrable_const _),integral_const_mul,
      integral_const,probReal_univ,one_smul,hz,add_zero]

private theorem count_mean (hg : 0 ≤ g) (hm : Measurable g) (bg : ∀ x, |g x| ≤ 1)
    (hb : 0 ≤ b) (hc : ∀ q x, refreshProduct M S.moves q g x ≤ g x + b)
    (n : ℕ) (hj : j ≤ k) :
    (∫ ω, count S g n j k ω ∂runLaw M.toSamplerData n) ≤
      population n * b * Real.exp (((k:ℝ)-j)/(n+1)) := by
  let μ := runLaw M.toSamplerData n
  let X k := ∫ ω, count S g n j k ω ∂μ
  have hN : 0 < population n := by unfold population; positivity
  have hX (k) : 0 ≤ X k := integral_nonneg (count_nonneg S hg n j k)
  suffices X k + population n * b ≤ population n * b * Real.exp (((k:ℝ)-j)/(n+1)) from
    (le_add_of_nonneg_right (mul_nonneg hN.le hb)).trans this
  induction k, hj using Nat.le_induction with
  | base =>
    have he : X j = 0 := by
      have ht (ω) : count S g n j j ω = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        unfold weight
        split <;> simp_all only [mul_zero,zero_mul]
      simp [X,ht]
    simp [he]
  | succ k hk ih =>
    let u := 1 / (n+1:ℝ)
    have hu : b ≤ u * (population n * b) := by
      unfold u population
      field_simp
      linarith
    have hv : X (k+1) ≤ (1+u)*X k + b := count_step S hg hm bg hb hc n hk
    have hw := mul_le_mul_of_nonneg_left ih (Real.exp_pos u).le
    rw [mul_left_comm,← Real.exp_add] at hw
    have he : u + ((k:ℝ)-j)/(n+1) = ((↑(k+1):ℝ)-j)/(n+1) := by
      unfold u
      push_cast
      ring
    rw [he] at hw
    refine le_trans ?_ hw
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp u)
      (add_nonneg (hX k) (mul_nonneg hN.le hb)))
    linarith only [hu,hv]

end Founder
open Founder

/-- Any positive fraction of the population. Families that entered
by j, including all their subsequent births, are omitted. -/
theorem gaussian_family_immigrant_fraction (M : Model d) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (n j k : ℕ), j ≤ k → ∀ {a : ℝ}, a ∈ Icc (0:ℝ) 1 →
      ∀ {ε : ℝ}, 0 < ε →
      (runLaw M.toSamplerData n).real {ω | population n * ε ≤ ∑ i,
        if familyRecord (.gaussian M) n j i ω (rankMark M a) = 0 then
          familyRecord (.gaussian M) n k i ω (rankMark M a) else 0} ≤
      D*a*Real.exp (((k:ℝ)-j)/(n+1)) / ε := by
  obtain ⟨D,hD,hd⟩ := gaussian_rank_kernel M
  refine ⟨D,hD,?_⟩
  intro n j k hj a ha ε hε
  let S := RefreshSchedule.gaussian M
  let g := rankMark M a
  have hp (q x) : refreshProduct M S.moves q g x ≤ g x + D*a := by
    rw [show S.moves = _ from RefreshSchedule.gaussian_moves M,
      refreshProduct_gaussian_eq_replacementTest M _ _ (rankMark_measurable M a)
        (rankMark_bound M a)]
    exact hd a ha q x
  have hg : 0 ≤ g := rankMark_nonneg M a
  have hm : Measurable g := rankMark_measurable M a
  have bg : ∀ x, |g x| ≤ 1 := rankMark_bound M a
  have h := (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (count_nonneg S hg n j k)) (count_integrable S hm bg n j k)
    (population n * ε)).trans (count_mean S hg hm bg (mul_nonneg hD ha.1) hp n hj)
  have hN : 0 < population n := by unfold population; positivity
  simp only [count,weight,S,g,ite_mul,one_mul,zero_mul] at h
  rw [le_div_iff₀ hε]
  apply le_of_mul_le_mul_left _ hN
  linarith only [h]

theorem gaussian_family_immigrant (M : Model d) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (n j k : ℕ), j ≤ k → ∀ {a : ℝ}, a ∈ Icc (0:ℝ) 1 →
      (runLaw M.toSamplerData n).real {ω | population n / 2 ≤ ∑ i,
        if familyRecord (.gaussian M) n j i ω (rankMark M a) = 0 then
          familyRecord (.gaussian M) n k i ω (rankMark M a) else 0} ≤
      D*a*Real.exp (((k:ℝ)-j)/(n+1)) := by
  obtain ⟨D,hD,h⟩ := gaussian_family_immigrant_fraction M
  refine ⟨2*D,by positivity,?_⟩
  intro n j k hj a ha
  have hu := h n j k hj ha (by norm_num : (0:ℝ) < 1/2)
  rw [div_eq_mul_one_div (population n) 2]
  exact hu.trans_eq (by ring)

end ParticleReview.Shrinking
