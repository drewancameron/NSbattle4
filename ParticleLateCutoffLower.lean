module

public import ParticleLateCutoffDrift

/-! # A lower bound for the total assigned to a small strict cut

Compensate for the initial error, the discounted innovations and
the event widths all at once. The remaining predictable process
loses at most C qᵢ / N of its value at each event. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling Real
namespace ParticleReview.Shrinking

private theorem exp_lower_recursion {a C E : ℝ} (ha : 0 ≤ a) (hE : 0 ≤ E)
    (q p T : ℕ → ℝ) (he : ∀ i, C*q i ∈ Icc (0:ℝ) (1/2))
    (hp : ∀ i, -(C * q i * T i) ≤ p i)
    (ht : ∀ i, |T i - (a + ∑ j ∈ Finset.range i, p j)| ≤ E)
    (k : ℕ) : a * exp (-2*C * ∑ i ∈ Finset.range k, q i) ≤ T k + 2 * E := by
  suffices a * exp (-2*C * ∑ i ∈ Finset.range k, q i) ≤ a +
      (∑ j ∈ Finset.range k, p j) + E by linarith only [this,(abs_le.mp (ht k)).1]
  induction k with
  | zero => simpa using hE
  | succ k ih =>
    have hx := (he k).1
    have hy := (he k).2
    have hb : exp (-2*C*q k) ≤ 1-C*q k := by
      rw [show -2*C*q k = -(2*(C*q k)) by ring,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith only [hy]))
      nlinarith only [mul_nonneg hx (sub_nonneg.mpr hy)]
    rw [Finset.sum_range_succ,Finset.sum_range_succ,mul_add,exp_add,← mul_assoc]
    apply (mul_le_mul_of_nonneg_left hb (by positivity)).trans
    apply (mul_le_mul_of_nonneg_right ih (by linarith only [hy])).trans
    linarith only [hp k,mul_le_mul_of_nonneg_left (abs_le.mp (ht k)).2 hx]

variable {d : ℕ} {M : Model d} {C : ℝ}

private theorem rank_approx (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (a : ℝ) (k : ℕ) :
    let S := RefreshSchedule.gaussian M
    let g := rankMark M a
    |gridTotal S g n ω k - (a + ∑ i ∈ Finset.range k, eventWeight n (i+1) *
        (predictiveGap S g n ω i + 2 / population n))| ≤
      |gridTotal S g n ω 0 - a| + lateNoiseSup S g n 0 ω / sqrt (population n) + 4 / population n := by
  intro S g
  have hp : 0 < population n := by unfold population; positivity
  have hr := sqrt_pos.mpr hp
  have hw := abs_lateWidth_le S (rankMark_bound M a) n ω (Nat.zero_le k)
  rw [show remainingWeight n 0 = 1 by simp [remainingWeight],mul_one,mul_one,
    show 2 / sqrt (population n) = sqrt (population n) * (2 / population n) by
      field_simp; rw [sq_sqrt hp.le]] at hw
  have he := gridTotal_late S g n ω (Nat.zero_le k)
  have hx : ∑ i ∈ Finset.range k, eventWeight n (i+1) ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact Finset.sum_nonneg fun _ _ => (eventWeight_succ_pos ..).le
    simpa [remainingWeight] using eventWeight_Ico_le n 0 k
  have hd := mul_le_mul_of_nonneg_right hx.2 (show 0 ≤ 2 / population n by positivity)
  have hd' := mul_nonneg hx.1 (show 0 ≤ 2 / population n by positivity)
  have hb := le_lateNoiseSup S (rankMark_bound M a) n 0 k ω
  simp only [latePredictive,show Finset.Ico 0 k = Finset.range k by ext; simp] at he
  simp only [mul_add (eventWeight n _),Finset.sum_add_distrib,← Finset.sum_mul]
  rw [abs_le]
  change |lateWidth S g n 0 k ω| ≤ _ at hw
  change |lateNoise S g n 0 k ω| ≤ lateNoiseSup S g n 0 ω at hb
  rw [show (4:ℝ)/population n = 2/population n + 2/population n by ring]
  have h₁ := mul_le_mul_of_nonneg_left hd hr.le
  have h₂ := mul_nonneg hr.le hd'
  constructor <;> apply le_of_mul_le_mul_left _ hr <;>
    simp only [mul_add,mul_sub,mul_neg,mul_div_cancel₀ _ hr.ne'] <;>
    linarith only [he,(abs_le.mp hw).1,(abs_le.mp hw).2,(abs_le.mp hb).1,(abs_le.mp hb).2,
      mul_le_mul_of_nonneg_left (le_abs_self (gridTotal S g n ω 0 - a)) hr.le,
      mul_le_mul_of_nonneg_left (neg_le_abs (gridTotal S g n ω 0 - a)) hr.le,h₁,h₂]

theorem rank_total_lower (h : WalkBound M C) {a : ℝ} (ha : 0 ≤ a)
    (n : ℕ) (hn : 2*C ≤ population n) (ω : Noise M.toSamplerData n) (k : ℕ) :
    let S := RefreshSchedule.gaussian M
    let g := rankMark M a
    a * exp (-2*C * ∑ i ∈ Finset.range k, S.currentMass n ω i / population n) ≤
      gridTotal S g n ω k + 2 * (|gridTotal S g n ω 0 - a| +
        lateNoiseSup S g n 0 ω / sqrt (population n) + 4 / population n) := by
  intro S g
  have hp : 0 < population n := by unfold population; positivity
  have hb : 0 ≤ lateNoiseSup S g n 0 ω :=
    (abs_nonneg _).trans (le_lateNoiseSup S (rankMark_bound M a) n 0 0 ω)
  apply exp_lower_recursion ha (by positivity) _ _ _ _ (fun i => rank_drift_lower h a n i ω)
    (rank_approx M n ω a) k
  intro i
  obtain ⟨hq,hu⟩ := S.currentMass_bounds n ω i
  have hC := h.pos
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ hp]
  linarith only [hn,mul_le_of_le_one_right hC.le hu]

end ParticleReview.Shrinking
