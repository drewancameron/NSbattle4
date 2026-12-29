module

public import ParticleBandFluctuation

/-! # Changing the level in the strict-cut predictor on a fixed prefix

Two deterministic levels with ratio tending to one have predictors whose
integrated absolute difference is negligible relative to the expected
initial count. Each predictor is compared with its own deterministic
centre, and the two centres differ by at most `exp J` times the level gap. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking

/-- The integrated distance from the predictor to its deterministic centre is
negligible relative to the expected initial count. -/
theorem band_predict_error {d : ℕ} (M : Model d) {x : Point d} {a : ℕ → ℝ} (hx : M.V x = 0)
    (J : ℕ) (ha : Tendsto a atTop (𝓝 0))
    (hs : Tendsto (fun n => population n * a n) atTop atTop) :
    Tendsto (fun n => (∑ i ∈ Finset.range (completed n J), ∫ ω,
        |bandPrediction M (a n) n ω i - a n / remainingWeight n i| ∂runLaw M.toSamplerData n) /
      (population n * a n)) atTop (𝓝 0) := by
  obtain ⟨B,hB,h⟩ := band_live_error M J ha hs
  have hl : ∀ᶠ n in atTop,
      bandCost M J (fun k => bandLiveGap M (a k) k) n ≤ J * B * sqrt (population n * a n) := by
    filter_upwards [h,Peak.large_cut hs] with n hn hp
    exact band_live_cost M J hB hp.1.le hn
  exact band_bracket_error M x J hs (band_drift hx J ha hs) hl

theorem band_predict_gap {d : ℕ} (M : Model d) {x : Point d} {a b : ℕ → ℝ} (hx : M.V x = 0)
    (J : ℕ) (hb : Tendsto b atTop (𝓝 0))
    (hs : Tendsto (fun n => population n * b n) atTop atTop)
    (ha : Tendsto (fun n => a n / b n) atTop (𝓝 1)) :
    Tendsto (fun n => (∑ i ∈ Finset.range (completed n J), ∫ ω,
      |bandPrediction M (a n) n ω i - bandPrediction M (b n) n ω i| ∂runLaw M.toSamplerData n) /
      (population n * b n)) atTop (𝓝 0) := by
  have hN (n : ℕ) : 0 < population n := by unfold population; positivity
  have hbp : ∀ᶠ n in atTop, 0 < b n := by
    filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
    by_contra h
    exact absurd hn (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (hN n).le (not_lt.mp h)))
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have h := ha.mul hb
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [hbp] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  have has : Tendsto (fun n => population n * a n) atTop atTop := by
    refine (ha.pos_mul_atTop one_pos hs).congr' ?_
    filter_upwards [hbp] with n hn
    field_simp
  have hA := band_predict_error M hx J ha0 has
  have hB := band_predict_error M hx J hb hs
  have hc : Tendsto (fun n => (J:ℝ) * exp J * |a n / b n - 1|) atTop (𝓝 0) := by
    have h := ((ha.sub_const 1).abs).const_mul ((J:ℝ) * exp J)
    simpa using h
  have hlim := ((hA.mul ha).add hB).add hc
  simp only [zero_mul,add_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hs.eventually (eventually_ge_atTop 0)] with n hn
    exact div_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _) hn
  filter_upwards [hbp,ha.eventually (lt_mem_nhds zero_lt_one)] with n hn hr
  have han : 0 < a n := (div_pos_iff_of_pos_right hn).mp hr
  have hp := hN n
  have hj : (completed n J : ℝ) ≤ population n * J := Nat.floor_le (by positivity)
  have hi (i) (hi : i ∈ Finset.range (completed n J)) :
      (∫ ω, |bandPrediction M (a n) n ω i - bandPrediction M (b n) n ω i|
        ∂runLaw M.toSamplerData n) ≤
      (∫ ω, |bandPrediction M (a n) n ω i - a n / remainingWeight n i|
        ∂runLaw M.toSamplerData n) +
      (∫ ω, |bandPrediction M (b n) n ω i - b n / remainingWeight n i|
        ∂runLaw M.toSamplerData n) + |a n - b n| * exp J := by
    have hu : Integrable (fun ω => |bandPrediction M (a n) n ω i - a n / remainingWeight n i|)
        (runLaw M.toSamplerData n) := ((bandPrediction_integrable M (a n) n i).sub
      (integrable_const (a n / remainingWeight n i))).abs
    have hv : Integrable (fun ω => |bandPrediction M (b n) n ω i - b n / remainingWeight n i|)
        (runLaw M.toSamplerData n) := ((bandPrediction_integrable M (b n) n i).sub
      (integrable_const (b n / remainingWeight n i))).abs
    have hw : |a n / remainingWeight n i - b n / remainingWeight n i| ≤ |a n - b n| * exp J := by
      rw [← sub_div,abs_div,div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [remainingWeight,abs_of_pos (exp_pos _),← exp_neg]
      apply exp_le_exp.mpr
      have hi' : (i:ℝ) ≤ population n * J :=
        (Nat.cast_le.mpr (Finset.mem_range.mp hi).le).trans hj
      unfold population at hi'
      rw [neg_div,neg_neg,div_le_iff₀ (by positivity)]
      linarith
    calc (∫ ω, |bandPrediction M (a n) n ω i - bandPrediction M (b n) n ω i|
          ∂runLaw M.toSamplerData n)
        ≤ ∫ ω, (|bandPrediction M (a n) n ω i - a n / remainingWeight n i| +
            |bandPrediction M (b n) n ω i - b n / remainingWeight n i| +
            |a n - b n| * exp J) ∂runLaw M.toSamplerData n := by
          apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            ((hu.add hv).add (integrable_const _))
          refine ae_of_all _ fun ω => ?_
          have h1 := abs_sub_le (bandPrediction M (a n) n ω i) (a n / remainingWeight n i)
            (bandPrediction M (b n) n ω i)
          have h2 := abs_sub_le (a n / remainingWeight n i) (b n / remainingWeight n i)
            (bandPrediction M (b n) n ω i)
          rw [abs_sub_comm (b n / remainingWeight n i)] at h2
          simp only [Pi.add_apply]
          linarith
      _ = _ := by
          have e1 := integral_add (hu.add hv) (integrable_const (|a n - b n| * exp J))
          have e2 := integral_add hu hv
          simp only [Pi.add_apply] at e1 e2
          rw [e1,e2,integral_const]
          simp
  have hsum := Finset.sum_le_sum hi
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul] at hsum
  have hk : (completed n J : ℝ) * (|a n - b n| * exp J) ≤
      population n * J * (|a n - b n| * exp J) :=
    mul_le_mul_of_nonneg_right hj (by positivity)
  have hab : |a n - b n| = b n * |a n / b n - 1| := by
    rw [← abs_of_pos hn,← abs_mul,abs_of_pos hn]
    congr 1
    field_simp
  apply (div_le_div_of_nonneg_right (hsum.trans (add_le_add le_rfl hk))
    (mul_pos hp hn).le).trans_eq
  rw [hab]
  field_simp

end ParticleReview.Shrinking
