module

public import ParticleLateDriftMoment
public import ParticleLateNoiseMax

/-! # Late variation of the completed total for a regular ordered product

One bound uniform in deterministic tests and events controls the
L² norm of the maximum increment from the start of a late window.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {n : ℕ} {f : Point d → ℝ} {A B C η : ℝ}

def lateGap (S : RefreshSchedule M) (f : Point d → ℝ) (n j k : ℕ)
    (ω : Noise M.toSamplerData n) :=
  ⨆ i : ℕ, if j ≤ i ∧ i ≤ k then
    |Real.sqrt (population n) * (gridTotal S f n ω i - gridTotal S f n ω j)| else 0

theorem le_lateGap (S : RefreshSchedule M) (bf : ∀ x, |f x| ≤ B)
    (ω : Noise M.toSamplerData n) {j i k : ℕ} (hji : j ≤ i) (hik : i ≤ k) :
    |Real.sqrt (population n) * (gridTotal S f n ω i - gridTotal S f n ω j)| ≤
      lateGap S f n j k ω := by
  have hB := (abs_nonneg _).trans (bf 0)
  unfold lateGap
  apply le_ciSup_of_le _ i
  · rw [ite_eq_left ⟨hji,hik⟩]
  refine ⟨Real.sqrt (population n) * (B+B),forall_mem_range.mpr fun a => ?_⟩
  split
  · rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans
      (add_le_add (abs_gridTotal S bf n ω a) (abs_gridTotal S bf n ω j))) (Real.sqrt_nonneg _)
  · positivity

private theorem prediction_le (S : RefreshSchedule M) (ω : Noise M.toSamplerData n)
    (j : ℕ) {i k : ℕ} (hik : i ≤ k) :
    |latePredictive S f n j i ω| ≤ Real.sqrt (population n) * predictionCost S f n j k ω := by
  rw [latePredictive,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simp only [abs_mul,abs_of_pos (eventWeight_succ_pos ..)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact fun _ h => Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp h).1,(Finset.mem_Ico.mp h).2.trans_le hik⟩
  · exact fun a _ _ => mul_nonneg (eventWeight_succ_pos n a).le (abs_nonneg _)

variable {S : RefreshSchedule M}

theorem TotalControl.scheduled_variation (hc : TotalControl S n A) (ha : 0 ≤ A)
    (h : ScheduleBound S C) (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    (hη : η ∈ Icc (0:ℝ) (r 1)) (j k : ℕ) (hv : 2 * remainingWeight n j ≤ η^2) :
    L2Cap (runLaw M.toSamplerData n) (lateGap S f n j k)
      (η * (10+10*C) * (1 + Real.sqrt (population n)*A)) := by
  have hr : 1 ≤ Real.sqrt (population n) := Real.one_le_sqrt.mpr
    (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hn : 0 < population n := by unfold population; positivity
  have hw : 0 < remainingWeight n j := Real.exp_pos _
  obtain ⟨hm,hl⟩ := lateNoiseSup_bound S hf bf n j
  have ht := ((L2Cap.of_norm hm hl).add
    ((hc.scheduled_prediction ha h hf bf hη j k hv).mul (Real.sqrt_nonneg (population n)))).add
      (L2Cap.const _ (by positivity : 0 ≤ 2 * 1 * remainingWeight n j))
  apply L2Cap.weaken (ht.upper ?_)
  · have he := hη.1
    have hp := h.pos
    have hv' : 2 * remainingWeight n j ≤ η := hv.trans (by
      nlinarith [hη.2.trans (show r 1 ≤ 1 from Real.exp_le_one_iff.mpr (by norm_num))])
    have hq : Real.sqrt (population n) * (2 / population n) ≤ 2 := by
      rw [← mul_div_assoc,div_le_iff₀ hn]
      nlinarith [Real.sq_sqrt hn.le]
    linarith only [hv',mul_le_mul_of_nonneg_left hq (show 0 ≤ η*(1+C) by positivity),
      he,mul_nonneg he hp.le,show 0 ≤ η*Real.sqrt (population n)*A by positivity,
      show 0 ≤ η*C*Real.sqrt (population n)*A by positivity]
  intro ω
  apply ciSup_le
  intro i
  split
  · next hi =>
      rw [gridTotal_late S f n ω hi.1]
      exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add
        ((le_lateNoiseSup S bf n j i ω).trans (le_abs_self _)) (prediction_le S ω j hi.2)))
        ((abs_lateWidth_le S bf n ω hi.1).trans (div_le_self (by positivity) hr)))
  · have hv0 : 0 ≤ predictionCost S f n j k ω :=
      Finset.sum_nonneg fun i _ => mul_nonneg (eventWeight_succ_pos n i).le (abs_nonneg _)
    change 0 ≤ |lateNoiseSup S f n j ω| + Real.sqrt (population n) * predictionCost S f n j k ω +
      2*1*remainingWeight n j
    positivity

theorem TotalControl.variation (hc : TotalControl (.gaussian M) n A) (ha : 0 ≤ A)
    (h : WalkBound M C) (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    (hη : η ∈ Icc (0:ℝ) (r 1)) (j k : ℕ) (hv : 2 * remainingWeight n j ≤ η^2) :
    L2Cap (runLaw M.toSamplerData n) (lateGap (.gaussian M) f n j k)
      (η * (10+10*C) * (1 + Real.sqrt (population n)*A)) := by
  exact hc.scheduled_variation ha h.schedule hf bf hη j k hv

end ParticleReview.Shrinking
