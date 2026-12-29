module

public import ParticleLateStopSharp

/-! # An upper bound on the time error in every dimension

Write p = 2b/d. The rate uses max(δ, 1/N) to preserve a polynomial
bound even for arbitrarily small tolerances. For p ≤ 1/2 the loss in
the exponent can be taken arbitrarily small. No limit distribution
at the endpoint rate is asserted. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

private theorem weighted_remainder {w : ℕ → ℝ} (hw : ∀ n, 0 < w n)
    (hl : Tendsto w atTop (𝓝 0)) (hδ : ∀ n, 0 < δ n) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ w n * (sqrt (population n) * |normalizedRemainder M δ n ω - M.evidence|)})
      atTop (𝓝 0) := by
  let b := fun n => δ n / (1+δ n)
  let u := fun n => b n * ε / w n
  have hb (n) : 0 < b n := div_pos (hδ n) (add_pos one_pos (hδ n))
  have hu (n) : 0 < u n := div_pos (mul_pos (hb n) he) (hw n)
  have htu : Tendsto (fun n => b n / u n) atTop (𝓝 0) := by
    rw [← zero_div ε]
    apply (hl.div_const ε).congr
    intro n
    unfold u
    field_simp [(hb n).ne',(hw n).ne']
  suffices h : Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ε ≤ w n * (sqrt (population n) * |normalizedRemainder M δ n ω - M.evidence|)})
      atTop (𝓝 0) by
    have hh := ENNReal.tendsto_ofReal h
    rw [ENNReal.ofReal_zero] at hh
    exact hh.congr fun _ => ofReal_measureReal
  apply tendsto_order.mpr
  refine ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le measureReal_nonneg,?_⟩
  intro η hη
  filter_upwards [normalizedRemainder_scaled_tail M hδ hu htu (half_pos hη)] with n hn
  refine (measureReal_mono ?_).trans_lt (hn.trans_lt (half_lt_self hη))
  intro ω hω
  change b n * ε / w n ≤ b n * sqrt (population n) * _
  rw [mul_div_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀' (hw n)).mpr hω) (hb n).le

private theorem scaled_log {x z s ε : ℝ} (hz : 0 < z) (hs : 1 ≤ s) (he : 0 < ε)
    (hx : s * |x-z| < min 1 ε * z / 2) : s * |log x - log z| < ε := by
  have hs' := zero_lt_one.trans_le hs
  have hx' : |x-z| < z/2 := (le_mul_of_one_le_left (abs_nonneg _) hs).trans_lt
    (hx.trans_le (by
      simpa using div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left 1 ε) hz.le) two_pos.le))
  have hxz : z/2 < x := by linarith [(abs_lt.mp hx').1]
  have hp := (half_pos hz).trans hxz
  have hh : s * |x-z| < ε * z / 2 := hx.trans_le (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_right 1 ε) hz.le) two_pos.le)
  have bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : s * (a-b) < ε * b) :
      s * (log a - log b) < ε := by
    rw [← Real.log_div ha.ne' hb.ne']
    refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha hb)) hs'.le).trans_lt ?_
    apply lt_of_mul_lt_mul_right _ hb.le
    rwa [mul_assoc,sub_mul,div_mul_cancel₀ _ hb.ne',one_mul]
  rw [← abs_of_pos hs',← abs_mul,abs_lt]
  constructor
  · rw [neg_lt,← mul_neg,neg_sub]
    apply bound hz hp
    have h := mul_le_mul_of_nonneg_left (neg_le_abs (x-z)) hs'.le
    linarith only [h,hh,mul_lt_mul_of_pos_left hxz he]
  · apply bound hp hz
    linarith only [hh,mul_le_mul_of_nonneg_left (le_abs_self (x-z)) hs'.le,mul_pos he hz]

private theorem rate_floor (n : ℕ) (a : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    (population n)^(1/2-θ) ≤ (max a (1 / population n))^θ * sqrt (population n) := by
  have hN : 0 < population n := by unfold population; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity : 0 ≤ 1 / population n) (le_max_right a _) hθ.le)
    (sqrt_nonneg _))
  rw [Real.rpow_sub hN,← Real.sqrt_eq_rpow,one_div,inv_rpow hN.le,inv_mul_eq_div]

/-- An upper bound for every sequence, retaining the dependence on the
tolerance until it falls below one population mesh width. -/
theorem shrinking_time_slow {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1/2)
    (hdim : 1/2 - peakExponent M < θ)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ (max (δ n) (1 / population n))^θ * sqrt (population n) *
        |t n - firstHitTime M (δ n) n ω|}) atTop (𝓝 0) := by
  let γ := max 0 (1-θ-peakExponent M)
  have hg : 0 ≤ γ := le_max_left ..
  have hγ : γ < 1/2 := max_lt (by norm_num) (by linarith)
  have hp : 0 < 1-γ-θ := by linarith
  have hp' : 1-γ-θ ≤ peakExponent M := by
    linarith [show 1-θ-peakExponent M ≤ γ from le_max_right ..]
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  let b := min 1 ε * M.evidence / 4
  have hb : 0 < b := by unfold b; positivity
  let w := fun n => (max (δ n) (1 / population n))^θ
  have hw (n) : 0 < w n := rpow_pos_of_pos (lt_max_of_lt_left (hδ n)) θ
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hl : Tendsto w atTop (𝓝 0) := stop_rpow_zero
    (by simpa using hd.max (hN.const_div_atTop 1)) hθ
  have hu := (weighted_remainder M hw hl hδ hb).add
    (shrinking_fluid_gap_scaled M hg (by linarith) (gaussian_small_cut_rate M hg hγ)
      hθ.le (Or.inr hγ) hp hp' hδ hd ht b hb)
  rw [zero_add] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => bot_le)
  intro n
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  let X := normalizedRemainder M δ n ω
  let Y := fluidRemainder M δ t n ω
  let s := w n * sqrt (population n)
  have hs : 1 ≤ s := (one_le_rpow
    (show 1 ≤ population n by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
    (sub_nonneg.mpr hθ')).trans (rate_floor n (δ n) hθ)
  have hm : 0 < fluidLiveMean M (t n) M.likelihood :=
    div_pos (remainderCentre_pos M (ht n).1.le) (Real.exp_pos _)
  have hy : log Y - log M.evidence = t n - firstHitTime M (δ n) n ω := by
    rw [show Y = fluidRemainder M δ t n ω from rfl,fluidRemainder,
      log_weight_time M hδ ht n ω hm,div_self hm.ne',Real.log_one,add_zero]
  change ε ≤ s * |t n - firstHitTime M (δ n) n ω| at hω
  rw [← hy] at hω
  change b ≤ w n * (sqrt (population n) * |X - M.evidence|) ∨
    b ≤ w n * (sqrt (population n) * |X - Y|)
  rw [← mul_assoc,← mul_assoc]
  by_contra! hbad
  apply hω.not_gt
  apply scaled_log hz hs he
  have hxy := mul_le_mul_of_nonneg_left (abs_sub_le Y X M.evidence)
    (zero_le_one.trans hs)
  rw [abs_sub_comm Y X,mul_add] at hxy
  change s * |X - M.evidence| < b ∧ s * |X - Y| < b at hbad
  unfold b at hbad
  linarith only [hxy,hbad.1,hbad.2]

/-- The time error is o in probability of N^(-β) for every positive
β below both 1/2 and the model exponent. -/
theorem shrinking_time_power {β : ℝ} (hβ : 0 < β) (hβ' : β < 1/2)
    (hdim : β < peakExponent M)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ (population n)^β * |t n - firstHitTime M (δ n) n ω|}) atTop (𝓝 0) := by
  have hθ := sub_pos.mpr hβ'
  have hu := shrinking_time_slow M hθ (by linarith) (by linarith) hδ hd ht ε he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => bot_le)
  intro n
  have h := rate_floor n (δ n) hθ
  rw [sub_sub_cancel] at h
  exact measure_mono fun _ hω => le_trans hω (mul_le_mul_of_nonneg_right h (abs_nonneg _))

end ParticleReview.Shrinking
