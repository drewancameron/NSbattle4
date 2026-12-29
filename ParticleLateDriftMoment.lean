module

public import ParticleLateAreaMoment
public import ParticleLateRegular
import RefreshGaussian
import RefreshGaussianRows
public import ParticleLateLive

/-! # Discounted variation of the prediction drift

The reference change of mark is divided by its deterministic volume.
The live error comparison uses two deterministic tests at that volume.
Only the cutoff displacement term needs an integral over rank.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {n : ℕ} {f : Point d → ℝ} {A C η : ℝ}

variable {S : RefreshSchedule M}

theorem TotalControl.scheduled_move (hc : TotalControl S n A) (h : ScheduleBound S C)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) (i : ℕ) (hs : 2*remainingWeight n i ≤ r 1) :
    L2Cap (runLaw M.toSamplerData n)
      (fun ω => |S.liveMean n ω i (scheduledMove S f (remainingWeight n i))|)
      (C * (A + A)) := by
  let v := remainingWeight n i
  have hv : 0 < v := Real.exp_pos _
  have hp := h.pos
  let g := fun x => scheduledMove S f v x / (C*v)
  have hg : Measurable g := (measurable_scheduledMove S hf v).div_const _
  have bg (x) : |g x| ≤ 1 := by
    unfold g
    rw [abs_div,abs_of_pos (mul_pos hp hv),div_le_iff₀ (mul_pos hp hv),one_mul]
    exact h.mark hf bf hv.le hs x
  have he : (∫ x, cutTest M v g x ∂M.prior) = 0 := by
    have ht (x) : cutTest M v g x = cutTest M v (scheduledMove S f v) x / (C*v) := by
      unfold cutTest g
      split <;> simp
    simp_rw [ht]
    rw [integral_div,scheduledMove_zero S h.rev hf bf,zero_div]
  apply ((hc.live hg bg i).mul hp.le).upper
  intro ω
  let L := S.liveMean n ω i
  have hL : L g = L (scheduledMove S f v) / (C*v) := by
    simp only [L,RefreshSchedule.liveMean,g,← Finset.sum_div]
    ring
  change |L (scheduledMove S f v)| ≤ C * |v * L g - ∫ x, cutTest M v g x ∂M.prior|
  rw [he,sub_zero,hL,← abs_of_pos hp,← abs_mul,abs_of_pos hp,← mul_assoc,mul_div_cancel₀ _ (mul_pos hp hv).ne']

def predictionCost (S : RefreshSchedule M) (f : Point d → ℝ) (n j k : ℕ)
    (ω : Noise M.toSamplerData n) :=
  ∑ i ∈ Finset.Ico j k, eventWeight n (i+1) * |predictiveGap S f n ω i|

theorem TotalControl.scheduled_prediction (hc : TotalControl S n A) (ha : 0 ≤ A)
    (h : ScheduleBound S C) (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    (hη : η ∈ Icc (0:ℝ) (r 1)) (j k : ℕ) (hv : 2 * remainingWeight n j ≤ η^2) :
    L2Cap (runLaw M.toSamplerData n) (predictionCost S f n j k)
      (η * (2 / population n + C * (A + A)) +
        C * (η * (A + 2 / population n) + η * A)) := by
  have hC := h.pos.le
  have hη' : η ∈ Icc (0:ℝ) 1 := ⟨hη.1,hη.2.trans
    (Real.exp_le_one_iff.mpr (by norm_num))⟩
  have hv' : 2 * remainingWeight n j ≤ η :=
    hv.trans (by nlinarith [hη'.1,hη'.2])
  have hs (i) (hi : j ≤ i) : 2 * remainingWeight n i ≤ r 1 := by
    refine le_trans ?_ (hv'.trans hη.2)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg
      (Nat.cast_le.mpr hi)) (by positivity))
  let U (i : ℕ) (ω : Noise M.toSamplerData n) :=
    eventWeight n (i+1) * (2 / population n +
      |S.liveMean n ω i (scheduledMove S f (remainingWeight n i))|)
  have hx : L2Cap (runLaw M.toSamplerData n) (fun ω => ∑ i ∈ Finset.Ico j k, U i ω)
      (η * (2 / population n + C * (A + A))) := by
    have h0 : 0 < population n := by unfold population; positivity
    have hn := L2Cap.sum (μ := runLaw M.toSamplerData n) (F := U)
      (A := fun i => eventWeight n (i+1) * (2 / population n + C * (A + A)))
      (Finset.Ico j k) (fun i hi =>
      ((L2Cap.const _ (by positivity : 0 ≤ 2 / population n)).add
        (hc.scheduled_move h hf bf i (hs i (Finset.mem_Ico.mp hi).1))).mul (eventWeight_succ_pos ..).le)
    apply hn.weaken
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right ((eventWeight_Ico_le ..).trans
      (by linarith [hη.1])) (by positivity)
  apply (hx.add ((hc.rankCost hη' j k hv).mul hC)).upper
  intro ω
  unfold Shrinking.rankCost predictionCost
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have he := h.drift hf bf n i ω (hs i (Finset.mem_Ico.mp hi).1)
  exact (mul_le_mul_of_nonneg_left he (eventWeight_succ_pos n i).le).trans_eq
    (by unfold U; ring)

theorem TotalControl.move (hc : TotalControl (.gaussian M) n A) (h : WalkBound M C)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) (i : ℕ) (hs : 2*remainingWeight n i ≤ r 1) :
    L2Cap (runLaw M.toSamplerData n)
      (fun ω => |(RefreshSchedule.gaussian M).liveMean n ω i (moveMark M f (remainingWeight n i))|)
      (C * (A + A)) := by
  have he : scheduledMove (.gaussian M) f (remainingWeight n i) =
      moveMark M f (remainingWeight n i) := by
    funext x
    rw [scheduledMove,moveMark,RefreshSchedule.gaussian_moves,
      refreshProduct_gaussian_eq_replacementTest M _ _ hf bf]
  rw [← he]
  exact hc.scheduled_move h.schedule hf bf i hs

theorem TotalControl.prediction (hc : TotalControl (.gaussian M) n A) (ha : 0 ≤ A)
    (h : WalkBound M C) (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    (hη : η ∈ Icc (0:ℝ) (r 1)) (j k : ℕ) (hv : 2 * remainingWeight n j ≤ η^2) :
    L2Cap (runLaw M.toSamplerData n) (predictionCost (.gaussian M) f n j k)
      (η * (2 / population n + C * (A + A)) +
        C * (η * (A + 2 / population n) + η * A)) := by
  exact hc.scheduled_prediction ha h.schedule hf bf hη j k hv

end ParticleReview.Shrinking
