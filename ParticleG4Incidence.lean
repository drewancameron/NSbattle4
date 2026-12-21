module

public import ParticleG4Record
public import ParticleFamilyIncidence

/-! # G4. The full record controls the shorter reset history

At a deterministic cut every passing historical occurrence is live or
every live occurrence passes. This alternative holds for all families
simultaneously, so absolute errors can be summed before dividing by N.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- When the cut is a strict sublevel of the physical boundary, all previous
deletions fail and the marked historical sum only sees survivors. -/
theorem resetRecord_eq_live_cut (n b k : ℕ) (hk : b ≤ k) (a : Label n) (ω : Noise M.toSamplerData n)
    {q : ℝ} (hb : q ≤ S.currentMass n ω k) (f : Point d → ℝ) :
    resetRecord S n b k a ω (cutTest M q f) = resetLive S n b k a ω (cutTest M q f) := by
  rw [resetRecord_eq_live_add_deleted S n b k hk]
  apply add_eq_left.mpr
  refine Finset.sum_eq_zero fun j hj => ?_
  have ht := hb.trans ((S.antitone_currentMass n ω (Finset.mem_Ico.mp hj |>.2).le).trans_eq
    (S.mass_deleted_succ n ω j).symm)
  simp [cutTest,ht.not_gt]

theorem resetLive_eq_live_cut (n b k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n)
    {q : ℝ} (hb : S.currentMass n ω k < q) (f : Point d → ℝ) :
    resetLive S n b k a ω (cutTest M q f) = resetLive S n b k a ω f := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [cutTest,ite_eq_left ((S.mass_live_le_currentMass n ω k i).trans_lt hb)]

theorem resetLive_record_cut_bound (n b k : ℕ) (hk : b ≤ k) (ω : Noise M.toSamplerData n) (q : ℝ)
    {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∑ a, |resetLive S n b k a ω f - resetRecord S n b k a ω (cutTest M q f)|) / population n ≤
      C * |1 - S.recordMean n ω k (cutTest M q (fun _ => 1))| := by
  let F (a : Label n) (g : Point d → ℝ) :=
    resetLive S n b k a ω g - resetRecord S n b k a ω (cutTest M q g)
  let u : Point d → ℝ := fun _ => 1
  have hN : 0 < population n := by unfold population; positivity
  have hC := (abs_nonneg _).trans (hb 0)
  let G (a : Label n) :=
    familyLive S n k a ω u - familyRecord S n k a ω (cutTest M q u)
  have he : (∑ a, G a) / population n =
      1 - S.recordMean n ω k (cutTest M q (fun _ => 1)) := by
    simp only [G,u,Finset.sum_sub_distrib,sub_div,sum_familyLive,sum_familyRecord]
    simp [RefreshSchedule.liveMean,Label]
    positivity
  rw [← he]
  by_cases hq : S.currentMass n ω k < q
  · have h (a : Label n) : |F a f| ≤ C * (-F a u) := by
      simp only [F,resetRecord_eq_live_add_deleted S n b k hk,resetLive_eq_live_cut S n b k a ω hq,
        sub_add_cancel_left,abs_neg,neg_neg,Finset.mul_sum]
      apply (Finset.abs_sum_le_sum_abs ..).trans
      refine Finset.sum_le_sum fun j _ => ?_
      unfold cutTest u
      split_ifs <;> simp [hb]
    apply (div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) hN.le).trans
    rw [← Finset.mul_sum,Finset.sum_neg_distrib,mul_div_assoc,neg_div]
    apply mul_le_mul_of_nonneg_left _ hC
    apply le_trans _ (neg_le_abs _)
    rw [← neg_div, ← neg_div]
    apply div_le_div_of_nonneg_right _ hN.le
    simp only [← Finset.sum_neg_distrib,F,G,resetRecord_eq_live_add_deleted S n b k hk,
      familyRecord_eq_live_add_deleted,resetLive_eq_live_cut S n b k _ ω hq,
      familyLive_eq_live_cut S n k _ ω hq,sub_add_cancel_left,neg_neg]
    rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ)]
    simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
      (fun _ _ _ => by unfold cutTest u; split <;> norm_num)
  · have h (a : Label n) : |F a f| ≤ C * F a u := by
      simp only [F,resetRecord_eq_live_cut S n b k hk a ω (le_of_not_gt hq),
        resetLive,← Finset.sum_sub_distrib,Finset.mul_sum]
      apply (Finset.abs_sum_le_sum_abs ..).trans
      refine Finset.sum_le_sum fun i _ => ?_
      unfold cutTest u
      split_ifs <;> simp [hb]
    apply (div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) hN.le).trans
    rw [← Finset.mul_sum,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    apply le_trans _ (le_abs_self _)
    simp only [F,G,resetRecord_eq_live_cut S n b k hk _ ω (le_of_not_gt hq),
      familyRecord_eq_live_cut S n k _ ω (le_of_not_gt hq),Finset.sum_sub_distrib,
      sub_div,sum_resetLive,sum_familyLive,le_refl]

end ParticleReview
