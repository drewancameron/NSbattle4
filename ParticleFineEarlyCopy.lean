module

public import ParticleOccupancyReciprocalDrift
import CutoffDynamics
import ParticleHitBound
import RefreshGaussianRows

/-! # Growth from one label to two inside a strict cut

Once the maximum is sufficiently small, a single inside label gives a
conditional chance at least 1/(2N) of gaining a label on each step until
the second arrives. This uses the survivor prediction after revealing the
fresh order, even when several survivors are tied with the victim. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set Filter Topology Real
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {n j k : ℕ} {a C : ℝ}

theorem strictCount_one_le {ω : Noise M.toSamplerData n} (h : 0 < strictCount M a n ω j) :
    1 ≤ strictCount M a n ω j := by
  obtain ⟨i,hi⟩ : ∃ i, M.mass (live M.toSamplerData n ω j i) < a := by
    by_contra! he
    exact h.ne' (Finset.sum_eq_zero fun i _ => ite_eq_right (he i).not_gt)
  rw [show (1:ℝ) = rankMark M a (live M.toSamplerData n ω j i) from (ite_eq_left hi).symm]
  exact Finset.single_le_sum (f := fun l => rankMark M a (live M.toSamplerData n ω j l))
    (fun _ _ => rankMark_nonneg ..) (Finset.mem_univ i)

private def oneLabel (M : Model d) (a C : ℝ) (n j k : ℕ) : Set (Noise M.toSamplerData n) :=
  {ω | 0 < strictCount M a n ω j ∧ C * currentMass M n ω j ≤ 1/2 ∧
    strictCount M a n ω k < 2}

private theorem oneLabel_meas (hj : j ≤ k) :
    MeasurableSet[deletionSigma M.toSamplerData n k] (oneLabel M a C n j k) := by
  let D := M.toSamplerData
  have hd : deletionSigma D n j ≤ deletionSigma D n k := by
    rcases hj.eq_or_lt with he|he
    · exact he ▸ le_rfl
    exact (deletionSigma_le_completed_succ D n j).trans
      (((completedFiltration D n).mono he).trans (completed_le_deletionSigma D n k))
  let : MeasurableSpace (Noise D n) := deletionSigma D n k
  exact (measurableSet_lt measurable_const ((measurable_strictCount_deletion M a n j).mono
    hd le_rfl)).inter ((measurableSet_le (((measurable_currentMass_deletion M n j).mono
    hd le_rfl).const_mul _) measurable_const).inter
    (measurableSet_lt (measurable_strictCount_deletion M a n k) measurable_const))

private theorem oneLabel_step (hC : WalkBound M C) (a : ℝ) (n : ℕ) (hj : j ≤ k) :
    let μ := runLaw M.toSamplerData n
    μ.real (oneLabel M a C n j (k+1)) ≤
      exp (-(1/2 / population n)) * μ.real (oneLabel M a C n j k) := by
  intro μ
  let D := M.toSamplerData
  let A := oneLabel M a C n j k
  let E := {ω | M.mass (birth D n ω (k+1)) < a}
  have hA : MeasurableSet[deletionSigma D n k] A := oneLabel_meas hj
  have hE : MeasurableSet E := measurableSet_lt
    (M.measurable_mass.comp (measurable_birth D n _)) measurable_const
  have hG := (deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _)
  have hcount (ω) (hw : ω ∈ A) :
      1 ≤ strictCount M a n ω k ∧ a ≤ currentMass M n ω k := by
    refine ⟨(strictCount_one_le hw.1).trans (strictCount_mono M a n ω hj),?_⟩
    by_contra! he
    apply hw.2.2.not_ge
    rw [strictCount_full he,population]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hs : oneLabel M a C n j (k+1) ⊆ A \ E := by
    intro ω hw
    have ha : ω ∈ A := ⟨hw.1,hw.2.1,(strictCount_mono M a n ω (Nat.le_succ k)).trans_lt hw.2.2⟩
    obtain ⟨hi,hq⟩ := hcount ω ha
    refine ⟨ha,fun he => hw.2.2.not_ge ?_⟩
    rw [strictCount_succ hq,show rankMark M a (birth D n ω (k+1)) = 1 from ite_eq_left he]
    linarith only [hi]
  have hg := rankMark_measurable M a
  have bg := rankMark_bound M a
  have hi := (borelBirthLaw D n k _ hg ⟨1,bg⟩).2.1
  have he : 1/2 / population n * μ.real A ≤ μ.real (A ∩ E) := by
    rw [← integral_indicator_one ((hG _ hA).inter hE),← Set.indicator_indicator,
      integral_indicator (hG _ hA)]
    change _ ≤ ∫ ω in A, rankMark M a (birth D n ω (k+1)) ∂μ
    rw [← setIntegral_condExp hG hi hA,mul_comm,← smul_eq_mul,← setIntegral_const]
    apply integral_mono_ae (integrable_const _) integrable_condExp.integrableOn
    filter_upwards [ae_restrict_of_ae (condExp_birth D n k _ hg ⟨1,bg⟩),
      ae_restrict_mem (hG _ hA)] with ω hω hw
    rw [hω]
    obtain ⟨hi,hq⟩ := hcount ω hw
    apply le_trans _ (strictCount_prediction hC hq)
    apply div_le_div_of_nonneg_right _ (by unfold population; positivity)
    have hb := (mul_le_mul_of_nonneg_left (antitone_currentMass M n ω hj) hC.pos.le).trans hw.2.1
    have hq' : 1/2 ≤ 1-C*currentMass M n ω k := by linarith only [hb]
    exact hq'.trans (le_mul_of_one_le_right (by linarith only [hq']) hi)
  refine (measureReal_mono hs).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (add_one_le_exp _) measureReal_nonneg))
  linarith only [he,measureReal_inter_add_sdiff (μ := μ) (s := A) hE]

private theorem oneLabel_bound (hC : WalkBound M C) (a : ℝ) (n : ℕ) (hj : j ≤ k) :
    (runLaw M.toSamplerData n).real (oneLabel M a C n j k) ≤
      exp (-(1/2 / population n)*((k:ℝ)-j)) := by
  induction k, hj using Nat.le_induction with
  | base =>
    rw [sub_self,mul_zero,exp_zero]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  | succ k hk ih =>
    refine (oneLabel_step hC a n hk).trans ((mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans_eq ?_)
    rw [← exp_add,Nat.cast_succ]
    congr 1
    ring

/-- Any fixed small cutoff holds with high probability at every
deterministic horizon escaping to infinity. -/
theorem fine_early_small (M : Model d) {H : ℕ → ℝ} (hH : Tendsto H atTop atTop)
    {C : ℝ} (hC : 0 < C) : Tendsto (fun n => (runLaw M.toSamplerData n).real
      {ω | 1/2 < C * currentMass M n ω (completed n (H n))}) atTop (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := ((eventually_ge_atTop 0).and
    (tendsto_exp_neg_atTop_nhds_zero.eventually_le_const
      (show 0 < (1:ℝ)/2/C by positivity))).exists
  obtain ⟨K,_,hk⟩ := hit_failure_bound (RefreshSchedule.gaussian M)
    (RefreshSchedule.gaussian_reversible M) hB (lt_add_one B) 1 one_pos
  simp only [pow_one,RefreshSchedule.gaussian_currentMass] at hk
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_
    ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop K)
  filter_upwards [hH.eventually_ge_atTop (B+1)] with n hn
  refine (measureReal_mono ?_).trans (hk n)
  intro ω hw
  have hq := antitone_currentMass M n ω (show completed n (B+1) ≤ completed n (H n) from
    Nat.floor_mono (mul_le_mul_of_nonneg_left hn (by unfold population; positivity)))
  exact hb.trans (((div_lt_iff₀' hC).mpr hw).le.trans hq)

/-- An early visit grows to two live labels by any later time separated
from it by a diverging number of population units. -/
theorem fine_second_visit (M : Model d) (a : ℕ → ℝ) {H T : ℕ → ℝ}
    (hH : Tendsto H atTop atTop) (hT : Tendsto (fun n => T n - H n) atTop atTop) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      0 < strictCount M (a n) n ω (completed n (H n)) ∧
      strictCount M (a n) n ω (completed n (T n)) < 2}) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := walkBound_exists M
  have he := tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_atTop_add_const_right atTop (-1:ℝ) hT).atTop_div_const two_pos)
  have h := (fine_early_small M hH hC.pos).add he
  rw [zero_add] at h
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ h
  filter_upwards [hH.eventually_ge_atTop 0,hT.eventually_ge_atTop 0] with n hh ht
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp := zero_lt_one.trans_le hN
  have hj : completed n (H n) ≤ completed n (T n) :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (sub_nonneg.mp ht) hp.le)
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    (add_le_add le_rfl ((oneLabel_bound hC (a n) n hj).trans ?_)))
  · rintro ω ⟨hi,hk⟩
    exact or_iff_not_imp_left.mpr fun hq => ⟨hi,le_of_not_gt hq,hk⟩
  have hi : (completed n (H n):ℝ) ≤ population n * H n := Nat.floor_le (mul_nonneg hp.le hh)
  have hk : population n * T n < (completed n (T n):ℝ)+1 := Nat.lt_floor_add_one _
  change _ ≤ exp (-((T n - H n + -1)/2))
  rw [exp_le_exp]
  field_simp
  linarith only [hi,hk,hN]

end ParticleReview.Shrinking
