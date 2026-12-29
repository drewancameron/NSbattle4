module

public import ParticleLateFamilyStep
public import ParticleLateCutoffUpper
public import ParticleLateEdgeWindow

/-! # A finite collection of founders covering half the live cloud

Once the live maximum lies in the strict cut, count the descendants of
founders already recorded in that cut by a fixed earlier time. If all
other families together have fewer than N/2 records there, one of the
early founders must have at least a fixed positive live fraction. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem rank_record_count (a : ℝ) (n j : ℕ) (ω : Noise M.toSamplerData n)
    (i : Label n) :
    familyRecord S n j i ω (rankMark M a) = 0 ∨ 1 ≤ familyRecord S n j i ω (rankMark M a) := by
  induction j with
  | zero =>
    simp only [familyRecord,Finset.range_zero,Finset.sum_empty,add_zero,rankMark,cutTest]
    split <;> simp
  | succ j ih =>
    rw [familyRecord_succ]
    have he : familyIncrement S n j i ω * rankMark M a (S.birth n ω (j+1)) = 0 ∨
        familyIncrement S n j i ω * rankMark M a (S.birth n ω (j+1)) = 1 := by
      unfold familyIncrement rankMark cutTest
      split <;> split <;> simp
    rcases he with h|h
    · rwa [h,add_zero]
    · rw [h]
      right
      exact le_add_of_nonneg_left (Founder.record_nonneg S (rankMark_nonneg M a) n j i ω)

theorem founder_cover {n j k : ℕ} {B a : ℝ} (hB : 0 < B) (ω : Noise M.toSamplerData n)
    (hq : S.currentMass n ω k < a)
    (he : ∑ i, familyRecord S n j i ω (rankMark M a) ≤ B)
    (hl : (∑ i, if familyRecord S n j i ω (rankMark M a) = 0 then
      familyRecord S n k i ω (rankMark M a) else 0) < population n / 2) :
    ∃ i, familyRecord S n j i ω (rankMark M a) ≠ 0 ∧
      1 / (2*B) * population n ≤ familyLiveCount S n k i ω := by
  by_contra! hm
  let g := rankMark M a
  let L := 1 / (2*B) * population n
  have hp : 0 < population n := by unfold population; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hh (i : Label n) : familyLiveCount S n k i ω ≤ L * familyRecord S n j i ω g +
      (if familyRecord S n j i ω g = 0 then familyRecord S n k i ω g else 0) := by
    rcases rank_record_count S a n j ω i with h|h
    · change familyRecord S n j i ω g = 0 at h
      rw [ite_eq_left h,h,mul_zero,zero_add]
      have hw (u : Label n) : g (S.live n ω k u) = 1 :=
        ite_eq_left ((S.mass_live_le_currentMass n ω k u).trans_lt hq)
      have hx : familyLiveCount S n k i ω = familyLive S n k i ω g := by
        simp [familyLive,familyLiveCount,hw]
      exact hx.trans_le (Founder.record_live S (rankMark_nonneg M a) n k i ω)
    · have hn : familyRecord S n j i ω g ≠ 0 := (zero_lt_one.trans_le h).ne'
      rw [ite_eq_right hn,add_zero]
      exact (hm i hn).le.trans (le_mul_of_one_le_right hL h)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  rw [sum_familyLiveCount,Finset.sum_add_distrib,← Finset.mul_sum] at hs
  have hu : L * B = population n / 2 := by unfold L; field_simp
  exact (hs.trans_lt (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left he hL) hl)).not_ge
    (by rw [hu]; linarith)

theorem founder_window {b : ℝ} (hb : 0 ≤ b) (J : ℕ) :
    ∀ᶠ n in atTop, let k := completed n (log (population n) + -b)
      let j := completed n J
      j ≤ k ∧ (k:ℝ) ≤ 2 * population n * log (population n) ∧
      population n * remainingWeight n k ≤ exp (b+1) ∧
      exp (((k:ℝ)-j)/(n+1)) ≤ 2 * population n * exp (-J:ℝ) ∧
      exp ((j:ℝ)/(n+1)) ≤ exp (2*J:ℝ) := by
  filter_upwards [edge_growth (-b),(edge_log_top (-b)).eventually (eventually_ge_atTop (J:ℝ))]
    with n hg ht
  intro k j
  have hp : 0 < population n := by unfold population; positivity
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hj : (j:ℝ) = population n * J := by
    unfold j completed
    rw [show population n * J = (↑((n+2)*J : ℕ) : ℝ) by simp [population], Nat.floor_natCast]
  have hu : (k:ℝ) ≤ population n * (log (population n) + -b) := Nat.floor_le
    (mul_nonneg hp.le ((Nat.cast_nonneg _).trans ht))
  have hj' : (J:ℝ) ≤ (j:ℝ) / (n+1) := by
    rw [hj,le_div_iff₀ (by positivity)]
    unfold population
    nlinarith [Nat.cast_nonneg (α := ℝ) J]
  refine ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left ht hp.le),hu.trans ?_,?_,?_,?_⟩
  · linarith only [mul_nonneg hp.le hb,mul_nonneg hp.le (log_nonneg hN)]
  · have hf : population n * (log (population n) + -b) < (k:ℝ)+1 := Nat.lt_floor_add_one _
    change population n * exp (-(k:ℝ) / population n) ≤ _
    conv_lhs => lhs; rw [← exp_log hp]
    rw [← exp_add,exp_le_exp,add_comm,← le_sub_iff_add_le,div_le_iff₀ hp]
    linarith only [hf,hN]
  · have h₀ : 1 ≤ population n * remainingWeight n k := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hg.2 hp.le)
      rw [edge_volume,neg_neg]
      exact one_le_exp_iff.mpr hb
    have h₁ : exp ((k:ℝ)/(n+1)) ≤ 2 * population n := by
      apply (le_mul_of_one_le_right (exp_pos _).le h₀).trans
      rw [mul_left_comm,mul_comm 2]
      exact mul_le_mul_of_nonneg_left hg.1 hp.le
    rw [sub_div,sub_eq_add_neg,exp_add]
    exact mul_le_mul h₁ (exp_le_exp.mpr (neg_le_neg hj')) (exp_pos _).le (by positivity)
  · rw [exp_le_exp,div_le_iff₀ (by positivity),hj]
    unfold population
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) J)]

end ParticleReview.Shrinking
