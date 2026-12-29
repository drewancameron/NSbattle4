module

public import ParticleBandLinear
import StoppingMeasurability

/-! # Two error scales on a fixed prefix

In the drift comparison we need cancellation to order little-oh of
the square root of the expected count. In the conditional variances,
an error of that order with a fixed constant is sufficient. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real NestedSampling Set
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (x : Point d) (J : ℕ) {a : ℕ → ℝ}

theorem bandLiveGap_integrable (b : ℝ) (n i : ℕ) :
    Integrable (fun ω => bandLiveGap M b n ω i) (runLaw M.toSamplerData n) := by
  refine Integrable.sub ?_ (integrable_const _)
  apply Integrable.of_bound _ 1 (ae_of_all _ fun ω =>
    abs_liveMean (.gaussian M) (rankMark_bound M b) n ω i)
  simp only [RefreshSchedule.gaussian_liveMean]
  exact (measurable_liveMean _ _ _ (rankMark_measurable M _)).aestronglyMeasurable

theorem bandDriftGap_integrable (b : ℝ) (n i : ℕ) :
    Integrable (fun ω => bandDriftGap M x b n ω i) (runLaw M.toSamplerData n) :=
  ((bandPrediction_integrable M b n i).sub (integrable_const _)).sub
    ((bandLiveGap_integrable M b n i).const_mul _)

/-- Integrate before summing, allowing each deterministic test to depend on the row. -/
def bandCost (F : ∀ n, Noise M.toSamplerData n → ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (completed n J), ∫ ω, |F n ω i| ∂runLaw M.toSamplerData n

theorem band_live_cost {B : ℝ} (hB : 0 ≤ B) {n : ℕ} (ha : 0 ≤ a n)
    (h : ∀ i ≤ completed n J, (∫ ω, |bandLiveGap M (a n) n ω i| ∂runLaw M.toSamplerData n)
      ≤ B * sqrt (a n / population n)) :
    bandCost M J (fun k => bandLiveGap M (a k) k) n ≤
      (J * B) * sqrt (population n * a n) := by
  have hn : 0 < population n := by unfold population; positivity
  have hj : (completed n J : ℝ) ≤ population n * J := Nat.floor_le (by positivity)
  apply (Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi).le).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hj (mul_nonneg hB (sqrt_nonneg _))).trans_eq
  rw [sqrt_div ha,sqrt_mul hn.le]
  have hs := sqrt_pos.mpr hn
  field_simp
  rw [sq_sqrt hn.le]
  ring

theorem band_bracket_error (hs : Tendsto (fun n => population n * a n) atTop atTop)
    (hd : Tendsto (fun n => bandCost M J (fun k => bandDriftGap M x (a k) k) n /
      sqrt (population n * a n)) atTop (𝓝 0))
    {B : ℝ} (hl : ∀ᶠ n in atTop, bandCost M J (fun k => bandLiveGap M (a k) k) n ≤
      B * sqrt (population n * a n)) :
    Tendsto (fun n => (∑ i ∈ Finset.range (completed n J), ∫ ω,
        |bandPrediction M (a n) n ω i - a n / remainingWeight n i| ∂runLaw M.toSamplerData n) /
      (population n * a n)) atTop (𝓝 0) := by
  have h := (hd.add_const B).div_atTop (tendsto_sqrt_atTop.comp hs)
  apply squeeze_zero' _ _ h
  · filter_upwards [hs.eventually (eventually_ge_atTop 0)] with n hn
    exact div_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _) hn
  filter_upwards [hl,hs.eventually (eventually_gt_atTop 0)] with n hn hp
  let N := population n * a n
  let A := bandCost M J (fun k => bandDriftGap M x (a k) k) n
  have hN : 0 < N := hp
  have hi (i) (_ : i ∈ Finset.range (completed n J)) :
      (∫ ω, |bandPrediction M (a n) n ω i - a n / remainingWeight n i| ∂runLaw M.toSamplerData n) ≤
      (∫ ω, |bandDriftGap M x (a n) n ω i| ∂runLaw M.toSamplerData n) +
      (∫ ω, |bandLiveGap M (a n) n ω i| ∂runLaw M.toSamplerData n) := by
    have hu := (bandDriftGap_integrable M x (a n) n i).abs
    have hv := (bandLiveGap_integrable M (a n) n i).abs
    rw [← integral_add hu hv]
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hu.add hv)
    refine ae_of_all _ fun ω => ?_
    have hc := rareHolding_mem_Icc M (i/population n) x
    simp only [Pi.add_apply,bandDriftGap]
    apply (abs_sub_le _ (rareHolding M (i/population n) x * bandLiveGap M (a n) n ω i +
      a n / remainingWeight n i) _).trans
    rw [add_sub_cancel_right,add_comm (_ * _) (_ / _),← sub_sub,abs_mul,abs_of_nonneg hc.1]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hc.2)
  have hh := Finset.sum_le_sum hi
  rw [Finset.sum_add_distrib] at hh
  apply (div_le_div_of_nonneg_right (hh.trans (add_le_add le_rfl hn)) hN.le).trans_eq
  change (A+B*sqrt N)/N = (A/sqrt N+B)/sqrt N
  have hr := sqrt_pos.mpr hN
  field_simp
  rw [sq_sqrt hN.le,mul_comm]

end ParticleReview.Shrinking
