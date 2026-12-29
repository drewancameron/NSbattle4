module

public import ParticleHorizonTail
public import ParticleHorizonTotal
public import ParticleLateNoise
import StoppingCrossing

/-! # Volume brackets for a strict cut on a single row

The completed marked total of a strict indicator is the mass assigned
by the quadrature. At an earlier deletion this mass lies on a known
side of the corresponding volume cell, even when the maximum is tied.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

def rankMark (M : Model d) (a : ℝ) := cutTest M a (fun _ => 1)

theorem rankMark_bound (M : Model d) (a : ℝ) (x : Point d) : |rankMark M a x| ≤ 1 := by
  unfold rankMark cutTest
  split <;> simp

theorem rankMark_measurable (M : Model d) (a : ℝ) : Measurable (rankMark M a) :=
  Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
    measurable_const measurable_const

theorem integral_rankMark (M : Model d) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    (∫ x, rankMark M a x ∂M.prior) = a := by
  change (∫ x, {y | M.mass y < a}.indicator (1 : Point d → ℝ) x ∂M.prior) = a
  rw [integral_indicator_one (measurableSet_lt M.measurable_mass measurable_const),
    prior_mass_cut M ha]

variable {n k i : ℕ} {ω : Noise M.toSamplerData n} {a : ℝ}

theorem rankMark_after (h : S.currentMass n ω i < a) (hi : i ≤ k) :
    remainingWeight n i ≤ gridTotal S (rankMark M a) n ω k := by
  have hr (x) (hx : M.mass x ≤ S.currentMass n ω i) : rankMark M a x = 1 :=
    ite_eq_left (hx.trans_lt h)
  have he := gridTotal_tail_oscillation S (f := rankMark M a) (a := 1) (b := 1)
    (fun x hx => by rw [hr x hx]; exact ⟨le_rfl,le_rfl⟩) hi
  rw [sub_self,mul_zero,abs_nonpos_iff,sub_eq_zero] at he
  have hl : S.liveMean n ω i (rankMark M a) = 1 := by
    have hc (j) := hr _ (S.mass_live_le_currentMass n ω i j)
    simp [RefreshSchedule.liveMean,hc,Label,show (n:ℝ)+2 ≠ 0 by positivity]
  rw [he,gridTotal,hl,mul_one]
  apply le_add_of_nonneg_left
  apply Finset.sum_nonneg
  intro j _
  refine mul_nonneg (eventWeight_succ_pos ..).le ?_
  unfold rankMark cutTest
  split <;> norm_num

theorem rankMark_before (h : a ≤ S.currentMass n ω i) (hi : i < k) :
    gridTotal S (rankMark M a) n ω k ≤ remainingWeight n (i+1) := by
  have hn : ∑ j ∈ Finset.range (i+1), eventWeight n (j+1) *
      rankMark M a (S.deleted n ω (j+1)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hh : a ≤ M.mass (S.deleted n ω (j+1)) := by
      rw [S.mass_deleted_succ]
      exact h.trans (S.antitone_currentMass n ω (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    simp [rankMark,cutTest,hh.not_gt]
  have hw := Finset.sum_Ico_eq_sub (fun j => eventWeight n (j+1) *
    rankMark M a (S.deleted n ω (j+1))) (show i+1 ≤ k from hi)
  rw [hn,sub_zero] at hw
  rw [gridTotal,← hw]
  have hd : (∑ j ∈ Finset.Ico (i+1) k, eventWeight n (j+1) *
      rankMark M a (S.deleted n ω (j+1))) ≤ ∑ j ∈ Finset.Ico (i+1) k, eventWeight n (j+1) :=
    Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (eventWeight_succ_pos ..).le
      ((le_abs_self _).trans (rankMark_bound ..))
  have hl := mul_le_of_le_one_right (show 0 ≤ remainingWeight n k from (Real.exp_pos _).le)
    ((le_abs_self _).trans (abs_liveMean S (rankMark_bound M a) n ω k))
  rw [Finset.sum_Ico_eq_sub (fun t => eventWeight n (t+1)) (show i+1 ≤ k from hi),sum_eventWeight,sum_eventWeight] at hd
  linarith only [hd,hl]

/-- For any strict mass cut, either every live particle lies in the cut
or all past deletions lie outside it. This includes ties at the cut. -/
theorem rankMark_split (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (a : ℝ) :
    (∀ j ∈ Finset.range k, a ≤ M.mass (S.deleted n ω (j+1))) ∨
    (∀ j, M.mass (S.live n ω k j) < a) := by
  rcases le_or_gt a (S.currentMass n ω k) with h|h
  · exact Or.inl fun j hj => by
      rw [S.mass_deleted_succ]
      exact h.trans (S.antitone_currentMass n ω (Finset.mem_range.mp hj).le)
  · exact Or.inr fun j => (S.mass_live_le_currentMass n ω k j).trans_lt h

end ParticleReview.Shrinking
