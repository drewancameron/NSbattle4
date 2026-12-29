module

public import ParticleHitBound
import all RefreshRank
import FluidTrim

/-! # Centred historical records after strict clearance

For a mark equal to c near the peak, the interpolated record grows at
exactly slope c after clearance. Once the fluid cutoff is also there,
the centring grows at the same slope. The equality holds on every
stream, with a fractional birth at either endpoint and all ties.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {f : Point d → ℝ} {b c B s t : ℝ}

theorem fluidRecord_increment_of_cut (hb : 0 ≤ b) (hs : b ≤ s) (ht : s ≤ t)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (hcut : ∀ x, M.mass x < r b → f x = c) :
    fluidRecordMean M t f - fluidRecordMean M s f = (t-s)*c := by
  have hs' := hb.trans hs
  have ht' := hs'.trans ht
  have he : EqOn (fun u => fluidLiveMean M u (replacementTest M (r u) f))
      (fun _ => c) (Ioo s t) := by
    intro u hu
    have hle : r u ≤ r b := Real.exp_le_exp.mpr (neg_le_neg (hs.trans hu.1.le))
    have h : cutTest M (r u) f = cutTest M (r u) (fun _ => c) := by
      funext x
      by_cases hx : M.mass x < r u
      · simp [cutTest,hx,hcut x (hx.trans_le hle)]
      · simp [cutTest,hx]
    dsimp only
    rw [fluidLiveMean_replacementTest M _ hf bf,fluidLiveMean,h]
    change fluidLiveMean M u (fun _ => c) = c
    rw [fluidLiveMean_eq_setIntegral,setIntegral_const,
      prior_mass_cut M (a := r u) ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (hs'.trans hu.1.le))⟩,smul_eq_mul,
      mul_div_cancel_left₀ _ (show r u ≠ 0 from (Real.exp_pos _).ne')]
  rw [fluidRecordMean_eq_prior_add_inflow M ht' hf bf,
    fluidRecordMean_eq_prior_add_inflow M hs' hf bf,add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (intervalIntegrable_fluidInflow M ht' hf bf)
      (intervalIntegrable_fluidInflow M hs' hf bf),
    intervalIntegral.integral_congr_Ioo_of_le ht he,intervalIntegral.integral_const,smul_eq_mul]

variable (S : RefreshSchedule M) {n : ℕ} {ω : Noise M.toSamplerData n}

theorem recordAt_increment_of_cut (ht : s ≤ t)
    (hcut : ∀ x, M.mass x < r b → f x = c)
    (hj : S.currentMass n ω (completed n s) < r b) :
    S.recordAt n ω t f - S.recordAt n ω s f = (t-s)*c := by
  have hN : 0 < population n := by unfold population; positivity
  have hk : completed n s ≤ completed n t := Nat.floor_mono (mul_le_mul_of_nonneg_left ht hN.le)
  have hb (i) (hi : completed n s ≤ i) : f (S.birth n ω (i+1)) = c :=
    hcut _ ((S.mass_birth_le_deleted n ω i).trans_lt ((S.mass_deleted_succ n ω i).trans_lt
      ((S.antitone_currentMass n ω hi).trans_lt hj)))
  have he : (∑ i ∈ Finset.Ico (completed n s) (completed n t), f (S.birth n ω (i+1))) =
      ((completed n t:ℝ) - completed n s) * c := by
    rw [Finset.sum_congr (g := fun _ => c) rfl (fun i hi => hb i (Finset.mem_Ico.mp hi).1),
      Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hk]
  rw [Finset.sum_Ico_eq_sub _ hk] at he
  rw [S.recordAt_add_fraction,S.recordAt_add_fraction,hb _ hk,hb _ le_rfl,
    RefreshSchedule.recordMean,RefreshSchedule.recordMean,add_sub_add_comm,add_sub_add_left_eq_sub,
    ← sub_div,he]
  field_simp
  ring

/-- One strict clearance suffices for the entire subsequent half-line. -/
theorem centeredRecord_eq_of_cut (hb : 0 ≤ b) (hs : b ≤ s) (ht : s ≤ t)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (hcut : ∀ x, M.mass x < r b → f x = c)
    (hj : S.currentMass n ω (completed n s) < r b) :
    S.centeredRecord n ω t f = S.centeredRecord n ω s f := by
  unfold RefreshSchedule.centeredRecord
  congr 1
  linarith only [recordAt_increment_of_cut S ht hcut hj,
    fluidRecord_increment_of_cut hb hs ht hf bf hcut]

/-- The same exceptional set bounds all later times, with no upper cap. -/
theorem centeredRecord_frozen_bound (hrev : S.Reversible) (hb : 0 ≤ b) (hs : b < s)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (hcut : ∀ x, M.mass x < r b → f x = c) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, (runLaw M.toSamplerData n).real
      {ω | ∃ t, s ≤ t ∧ S.centeredRecord n ω t f ≠ S.centeredRecord n ω s f} ≤
      C / Real.sqrt (population n)^p := by
  obtain ⟨C,hC,h⟩ := hit_failure_bound S hrev hb hs p hp
  refine ⟨C,hC,fun n => le_trans (measureReal_mono ?_) (h n)⟩
  rintro ω ⟨t,ht,hne⟩
  exact le_of_not_gt fun hj => hne (centeredRecord_eq_of_cut S hb hs.le ht hf bf hcut hj)

end ParticleReview.Shrinking
