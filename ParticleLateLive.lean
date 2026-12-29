module

public import ParticleLateBound

/-! # Weighted live means from completed totals

The live contribution and the completed total restricted to a strict
cut differ by at most the discrepancy of their assigned weights. The
comparison counts every tied label separately. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M}
  {n : ℕ} {A : ℝ} {f : Point d → ℝ}

/-- Either all old deletions miss the strict cut, or the entire current
live cloud passes it. The mark need not be measurable for this comparison. -/
theorem live_cut_total_le (S : RefreshSchedule M) (bf : ∀ x, |f x| ≤ 1)
    (n i : ℕ) (ω : Noise M.toSamplerData n) (a : ℝ) :
    |remainingWeight n i * S.liveMean n ω i f - gridTotal S (cutTest M a f) n ω i| ≤
      |gridTotal S (rankMark M a) n ω i - remainingWeight n i| := by
  have hv : 0 ≤ remainingWeight n i := (Real.exp_pos _).le
  rcases rankMark_split S n ω i a with hd | hl
  · have hzero (g : Point d → ℝ) (w : ℕ → ℝ) :
        (∑ j ∈ Finset.range i, w j * cutTest M a g (S.deleted n ω (j+1))) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [cutTest,(hd j hj).not_gt]
    have he (g : Point d → ℝ) : S.recordMean n ω i (cutTest M a g) =
        S.liveMean n ω i (cutTest M a g) := by
      have hz := hzero g (fun _ => 1)
      simp only [one_mul] at hz
      rw [S.recordMean_eq_liveMean_add_deleted,hz,zero_div,add_zero]
    have hb := live_record_cut_bound S n ω i a bf
    rw [he,he,one_mul] at hb
    rw [gridTotal,rankMark,gridTotal,hzero,hzero,zero_add,zero_add,← mul_sub,
      abs_sub_comm (remainingWeight n i * S.liveMean n ω i (cutTest M a (fun _ => 1))),
      ← mul_one_sub,abs_mul,abs_mul,abs_of_nonneg hv]
    exact mul_le_mul_of_nonneg_left hb hv
  · have he (g : Point d → ℝ) :
        S.liveMean n ω i (cutTest M a g) = S.liveMean n ω i g := by
      simp [RefreshSchedule.liveMean,cutTest,hl]
    have hone : S.liveMean n ω i (fun _ => 1) = 1 := by
      simp [RefreshSchedule.liveMean,Label,show (n:ℝ)+2 ≠ 0 by positivity]
    rw [gridTotal,rankMark,gridTotal,he,he,hone,mul_one,sub_add_cancel_right,
      abs_neg,add_sub_cancel_right]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply le_trans _ (le_abs_self _)
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul,abs_of_pos (eventWeight_succ_pos _ _)]
    apply mul_le_mul_of_nonneg_left _ (eventWeight_succ_pos _ _).le
    unfold cutTest
    split <;> simp [bf]

/-- The same deterministic-volume cut is used for the signed mark and
the unit mark, so the two completed-total bounds apply without selection. -/
theorem TotalControl.live (h : TotalControl S n A) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ 1) (i : ℕ) :
    L2Cap (runLaw M.toSamplerData n)
      (fun ω => |remainingWeight n i * S.liveMean n ω i f -
        ∫ x, cutTest M (remainingWeight n i) f x ∂M.prior|) (A + A) := by
  let v := remainingWeight n i
  have hv : v ∈ Icc (0:ℝ) 1 := ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))⟩
  have hm : Measurable (cutTest M v f) := Measurable.ite
    (measurableSet_lt M.measurable_mass measurable_const) hf measurable_const
  have hb (x) : |cutTest M v f x| ≤ 1 := by unfold cutTest; split <;> simp [bf]
  apply ((h.rank hv i).add (h hm hb i)).upper
  intro ω
  exact (abs_sub_le _ (gridTotal S (cutTest M v f) n ω i) _).trans
    (add_le_add (live_cut_total_le S bf n i ω v) le_rfl)

end ParticleReview.Shrinking
