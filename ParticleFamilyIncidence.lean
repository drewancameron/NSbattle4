module

public import ParticleFamilyRecord

/-! # Comparing marked live and historical family sums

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
theorem familyRecord_eq_live_cut (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n)
    {b : ℝ} (hb : b ≤ S.currentMass n ω k) (f : Point d → ℝ) :
    familyRecord S n k a ω (cutTest M b f) = familyLive S n k a ω (cutTest M b f) := by
  rw [familyRecord_eq_live_add_deleted]
  apply add_eq_left.mpr
  refine Finset.sum_eq_zero fun j hj => ?_
  have ht := hb.trans ((S.antitone_currentMass n ω (Finset.mem_range.mp hj).le).trans_eq
    (S.mass_deleted_succ n ω j).symm)
  simp [cutTest,ht.not_gt]

theorem familyLive_eq_live_cut (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n)
    {b : ℝ} (hb : S.currentMass n ω k < b) (f : Point d → ℝ) :
    familyLive S n k a ω (cutTest M b f) = familyLive S n k a ω f := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [cutTest,ite_eq_left ((S.mass_live_le_currentMass n ω k i).trans_lt hb)]

theorem familyLive_record_cut_bound (n k : ℕ) (ω : Noise M.toSamplerData n) (b : ℝ)
    {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∑ a, |familyLive S n k a ω f - familyRecord S n k a ω (cutTest M b f)|) / population n ≤
      C * |1 - S.recordMean n ω k (cutTest M b (fun _ => 1))| := by
  let F (a : Label n) (g : Point d → ℝ) :=
    familyLive S n k a ω g - familyRecord S n k a ω (cutTest M b g)
  let u : Point d → ℝ := fun _ => 1
  have hN : 0 < population n := by unfold population; positivity
  have hC := (abs_nonneg _).trans (hb 0)
  have he : (∑ a, F a u) / population n =
      1 - S.recordMean n ω k (cutTest M b (fun _ => 1)) := by
    simp only [F,u,Finset.sum_sub_distrib,sub_div,sum_familyLive,sum_familyRecord]
    simp [RefreshSchedule.liveMean,Label]
    positivity
  rw [← he]
  by_cases hq : S.currentMass n ω k < b
  · have h (a : Label n) : |F a f| ≤ C * (-F a u) := by
      simp only [F,familyRecord_eq_live_add_deleted,familyLive_eq_live_cut S n k a ω hq,
        sub_add_cancel_left,abs_neg,neg_neg,Finset.mul_sum]
      apply (Finset.abs_sum_le_sum_abs ..).trans
      refine Finset.sum_le_sum fun j _ => ?_
      unfold cutTest u
      split_ifs <;> simp [hb]
    apply (div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) hN.le).trans
    rw [← Finset.mul_sum,Finset.sum_neg_distrib,mul_div_assoc,neg_div]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) hC
  · have h (a : Label n) : |F a f| ≤ C * F a u := by
      simp only [F,familyRecord_eq_live_cut S n k a ω (le_of_not_gt hq),
        familyLive,← Finset.sum_sub_distrib,Finset.mul_sum]
      apply (Finset.abs_sum_le_sum_abs ..).trans
      refine Finset.sum_le_sum fun i _ => ?_
      unfold cutTest u
      split_ifs <;> simp [hb]
    apply (div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) hN.le).trans
    rw [← Finset.mul_sum,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) hC

/-- At each event the sum of absolute changes across families is at most
twice the mark envelope. -/
theorem familyLive_l1 (n : ℕ) (ω : Noise M.toSamplerData n) {k l : ℕ} (hl : k ≤ l)
    {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    ∑ a, |familyLive S n l a ω f - familyLive S n k a ω f| ≤ 2*C*((l:ℝ)-k) := by
  induction l, hl using Nat.le_induction with
  | base => simp
  | succ l hl ih =>
    let u := family S n ω l (parentLabel S n l ω)
    let v := family S n ω l (victimLabel S n l ω)
    have hs (a : Label n) : |familyLive S n (l+1) a ω f - familyLive S n l a ω f| ≤
        (if u = a then C else 0) + (if v = a then C else 0) := by
      rw [familyLive_succ,familyLive_eq S n l,add_sub_add_right_eq_sub]
      apply (abs_sub ..).trans
      apply add_le_add
      · unfold u familyIncrement
        split <;> simp [hb]
      · unfold v
        split <;> simp [hb]
    apply (Finset.sum_le_sum fun a _ => (abs_sub_le _ (familyLive S n l a ω f) _).trans
      (add_le_add (hs a) le_rfl)).trans
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,Nat.cast_succ]
    linarith

end ParticleReview
