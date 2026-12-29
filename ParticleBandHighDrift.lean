module

public import ParticleBandHighArea
public import ParticleLateDriftMoment
import RefreshGaussian
import RefreshGaussianRows

/-! # Discounted prediction costs in twelfth moment

The live comparison charges two deterministic strict cuts. Integrate
the rank error only up to the prescribed volume, charging a further
indicator if the live cloud has not entered this region. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking.High
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M}
  {n : ℕ} {A : ℝ} {f : Point d → ℝ}

theorem TotalControl.live (h : TotalControl S n A) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ 1) (i : ℕ) :
    Cap (runLaw M.toSamplerData n)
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

variable {η C : ℝ}

theorem TotalControl.rankCost (h : TotalControl S n A)
    (hη : η ∈ Icc (0:ℝ) 1) (j k : ℕ) (hv : 2 * remainingWeight n j ≤ η^2) :
    Cap (runLaw M.toSamplerData n) (Shrinking.rankCost S n j k)
      (η * (A + 2/population n) + η * A) := by
  have h0 := hη.1
  have hv' : 2 * remainingWeight n j ≤ η :=
    hv.trans (by nlinarith [hη.2])
  apply ((h.area hη j k).add ((h.rank hη k).mul h0)).upper
  intro ω
  have hp : 0 ≤ ∫ a in Ioc 0 η, mismatch S n j k a ω :=
    integral_nonneg fun a => (mismatch_bounds S n j k a ω).1
  have hr := mul_nonneg h0 (abs_nonneg (gridTotal S (rankMark M η) n ω k - η))
  by_cases hjk : j < k
  · rcases le_or_gt (S.currentMass n ω j) η with hq|hq
    · exact (rank_area_le S n j k ω hq (by linarith)).trans (le_add_of_nonneg_right hr)
    have hu := rankMark_before S hq.le hjk
    have hw : remainingWeight n (j+1) ≤ remainingWeight n j :=
      sub_nonneg.mp (eventWeight_succ_pos n j).le
    apply le_trans _ (le_add_of_nonneg_left hp)
    apply le_trans _ (show remainingWeight n j ≤ η *
        |gridTotal S (rankMark M η) n ω k - η| from by
      have hu' : η/2 ≤ |gridTotal S (rankMark M η) n ω k - η| := by
        linarith [neg_le_abs (gridTotal S (rankMark M η) n ω k - η)]
      nlinarith [mul_le_mul_of_nonneg_left hu' h0])
    apply le_trans _ (eventWeight_Ico_le n j k)
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_of_le_one_right (eventWeight_succ_pos ..).le
    have hv0 : 0 ≤ remainingWeight n i := (Real.exp_pos _).le
    have hv1 : remainingWeight n i ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))
    exact abs_sub_le_iff.mpr ⟨by linarith [(S.currentMass_bounds n ω i).2],
      by linarith [(S.currentMass_bounds n ω i).1]⟩
  · simp only [Shrinking.rankCost,Finset.Ico_eq_empty_of_le (not_lt.mp hjk),Finset.sum_empty]
    exact add_nonneg hp hr

theorem TotalControl.scheduled_move (hc : TotalControl S n A) (h : ScheduleBound S C)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) (i : ℕ) (hs : 2*remainingWeight n i ≤ r 1) :
    Cap (runLaw M.toSamplerData n)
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

theorem TotalControl.scheduled_prediction (hc : TotalControl S n A) (ha : 0 ≤ A)
    (h : ScheduleBound S C) (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    (hη : η ∈ Icc (0:ℝ) (r 1)) (j k : ℕ) (hv : 2 * remainingWeight n j ≤ η^2) :
    Cap (runLaw M.toSamplerData n) (predictionCost S f n j k)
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
  have hx : Cap (runLaw M.toSamplerData n) (fun ω => ∑ i ∈ Finset.Ico j k, U i ω)
      (η * (2 / population n + C * (A + A))) := by
    have h0 : 0 < population n := by unfold population; positivity
    have hn := Cap.sum (μ := runLaw M.toSamplerData n) (F := U)
      (A := fun i => eventWeight n (i+1) * (2 / population n + C * (A + A)))
      (Finset.Ico j k) (fun i hi =>
      ((Cap.const _ (by positivity : 0 ≤ 2 / population n)).add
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
    Cap (runLaw M.toSamplerData n)
      (fun ω => |(RefreshSchedule.gaussian M).liveMean n ω i (moveMark M f (remainingWeight n i))|)
      (C * (A + A)) := by
  have he : scheduledMove (.gaussian M) f (remainingWeight n i) =
      moveMark M f (remainingWeight n i) := by
    funext x
    rw [scheduledMove,moveMark,RefreshSchedule.gaussian_moves,
      refreshProduct_gaussian_eq_replacementTest M _ _ hf bf]
  rw [← he]
  exact hc.scheduled_move h.schedule hf bf i hs

end ParticleReview.Shrinking.High
