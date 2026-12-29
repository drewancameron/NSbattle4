module

public import ParticleBandHighTail
public import ParticleBandBase
public import ParticleLateStopFluid

/-! # Tail control for the assigned weight at the strict hit

A fixed multiple of the exact crossing rank suffices as a localization
cut for all tail levels. Outside this range the deterministic upper bound
on the stopped weight makes the event empty. Inside it, compare the live
likelihood with the deterministic crossing mean on the same row.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

private theorem stopped_weight_algebra {a b v R D X Y Z m : ℝ}
    (hb : 0 < b) (hR : 0 < R) (hD : 0 < D) (hm : 1/2 ≤ m)
    (ha : a * m = b * Z) (hv : b * Y = v * m)
    (hz : b * R * |X - Z| ≤ D)
    (hgap : (2 * b + D / R) * (R * |X - Y|) ≤ 17 * (1/4) * D) :
    R * |v - a| < 10 * D := by
  have he : |v-a| * m = b * |Y-Z| := by
    rw [← abs_of_pos (show 0 < m by linarith), ← abs_mul, sub_mul, ha, ← hv,
      ← mul_sub, abs_mul, abs_of_pos hb]
  have h1 := mul_le_mul_of_nonneg_left hm (abs_nonneg (v-a))
  rw [he] at h1
  have h2 := abs_sub_le Y X Z
  rw [abs_sub_comm Y X] at h2
  have h3 : 2 * b * (R * |X - Y|) ≤ 17 * (1/4) * D :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ D / R))
      (by positivity)).trans hgap
  linarith only [mul_le_mul_of_nonneg_left h1 hR.le,
    mul_le_mul_of_nonneg_left h2 (mul_pos hR hb).le,h3,hz,hD]

private theorem stopped_weight_bound (hδ : ∀ n, 0 < δ n)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (n : ℕ) {A D η : ℝ} (hD : 0 < D) (hA : A ∈ Icc (0:ℝ) 1) (ha : r (t n) ≤ A)
    (hb : δ n / (1 + δ n) + D / sqrt (population n) ≤ A)
    (h : ∀ x, M.mass x < A → 1 - 1/4 ≤ M.likelihood x)
    (hs : SmallCutBound M n A D η)
    (hr : (runLaw M.toSamplerData n).real {ω |
      D ≤ δ n / (1+δ n) * sqrt (population n) *
        |normalizedRemainder M δ n ω - M.evidence|} ≤ η) :
    (runLaw M.toSamplerData n).real {ω | 10 * D ≤ sqrt (population n) *
      |remainingWeight n (stopIndex M.toSamplerData n ω (δ n)) - r (t n)|} ≤ 5 * η := by
  have hf := gaussian_stop_fluid_bound M hδ ht n hD hA ha hb (by norm_num : (0:ℝ) < 1/4)
    le_rfl h hs hr
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    ((add_le_add hr hf).trans_eq (by ring)))
  intro ω hω
  by_contra hbad
  have hd := hδ n
  have hm : 1/2 ≤ fluidLiveMean M (t n) M.likelihood :=
    le_trans (by norm_num) (peak_mean_bound (ht n).1.le ha h).1
  have hy : δ n / (1 + δ n) * fluidRemainder M δ t n ω =
      remainingWeight n (stopIndex M.toSamplerData n ω (δ n)) *
        fluidLiveMean M (t n) M.likelihood := by
    unfold fluidRemainder
    field_simp
  exact (stopped_weight_algebra (by positivity) (by unfold population; positivity) hD hm
    (crossing_fraction M hd (ht n).2) hy
    (X := normalizedRemainder M δ n ω)
    (lt_of_not_ge fun he => hbad (.inl he)).le (le_of_not_gt fun he => hbad (.inr he))).not_ge hω

private theorem stopped_remainder_bound (hδ : ∀ n, 0 < δ n) (n : ℕ) {y D η : ℝ}
    (hy : 1 ≤ y) (hD : δ n / (1 + δ n) * (y + y) ≤ D) (hs : SmallCutBound M n 1 y η) :
    (runLaw M.toSamplerData n).real {ω |
      D ≤ δ n / (1+δ n) * sqrt (population n) *
        |normalizedRemainder M δ n ω - M.evidence|} ≤ η := by
  have he := hs (EvidenceBounds.likelihood M).meas
    (fun x => (abs_of_pos (M.likelihood_pos x)).trans_le (M.likelihood_le_one x))
    (fun x hx => ((M.mass_lt_one x).not_ge hx).elim)
  refine (measureReal_mono ?_).trans he
  intro ω hω
  let k := stopIndex M.toSamplerData n ω (δ n)
  let R := sqrt (population n)
  have hp : 0 < population n := by unfold population; positivity
  have hR : 0 < R := sqrt_pos.mpr hp
  have h1 : 1 ≤ R := one_le_sqrt.mpr (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hsq : R^2 = population n := sq_sqrt hp.le
  have hgap : R * |normalizedRemainder M δ n ω - total M.toSamplerData n ω k| ≤ y := by
    apply (mul_le_mul_of_nonneg_left (normalizedRemainder_gap M hδ n ω) hR.le).trans
    rw [← mul_div_assoc,mul_one]
    exact (div_le_one hp |>.mpr (by nlinarith only [h1,hsq])).trans hy
  refine ⟨k,?_⟩
  have heq : gridTotal (.gaussian M) M.likelihood n ω k = total M.toSamplerData n ω k :=
    RefreshSchedule.gaussian_total M n ω k
  rw [heq]
  have hd := hδ n
  have hle : y + y ≤ R * |normalizedRemainder M δ n ω - M.evidence| := by
    apply le_of_mul_le_mul_left _ (show 0 < δ n / (1 + δ n) by positivity)
    rw [← mul_assoc]
    exact hD.trans hω
  have htr := mul_le_mul_of_nonneg_left (abs_sub_le (normalizedRemainder M δ n ω)
    (total M.toSamplerData n ω k) M.evidence) hR.le
  change y ≤ R * |total M.toSamplerData n ω k - M.evidence|
  linarith only [hle,htr,hgap]

private theorem stopped_weight_row (hδ : ∀ n, 0 < δ n)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (n : ℕ) {A y η : ℝ} (hy : 1 ≤ y) (hη : 0 ≤ η)
    (hA : A ∈ Icc (0:ℝ) 1) (ha : r (t n) ≤ A)
    (hb : 2 * (δ n / (1+δ n)) ≤ A)
    (hsmall : 20 * (δ n / (1+δ n)) ≤ sqrt (r (t n)))
    (h : ∀ x, M.mass x < A → 1 - 1/4 ≤ M.likelihood x)
    (hs : SmallCutBound M n A (y * sqrt (r (t n)) / 10) η)
    (hu : SmallCutBound M n 1 y η) :
    (runLaw M.toSamplerData n).real {ω | y * bandWidth n (t n) ≤
      |remainingWeight n (stopIndex M.toSamplerData n ω (δ n)) - r (t n)|} ≤ 5 * η := by
  have hr : 0 < r (t n) := exp_pos _
  have hN : 0 < population n := by unfold population; positivity
  have hR := sqrt_pos.mpr hN
  have hy' : 0 < y := zero_lt_one.trans_le hy
  by_cases hw : y * bandWidth n (t n) ≤ A
  · let D := y * sqrt (r (t n)) / 10
    have hD : 0 < D := by unfold D; positivity
    have hD' : δ n / (1+δ n) * (y+y) ≤ D := by
      unfold D
      linarith only [mul_le_mul_of_nonneg_left hsmall hy'.le]
    have hb' : δ n / (1+δ n) + D / sqrt (population n) ≤ A := by
      rw [bandWidth,sqrt_div hr.le,← mul_div_assoc] at hw
      unfold D
      rw [div_right_comm]
      linarith only [hw,hb,hA.1]
    have hh := stopped_weight_bound M hδ ht n hD hA ha hb' h hs
      (stopped_remainder_bound M hδ n hy hD' hu)
    refine (measureReal_mono ?_).trans hh
    intro ω hω
    change y * bandWidth n (t n) ≤ _ at hω
    rw [bandWidth,sqrt_div hr.le,← mul_div_assoc,div_le_iff₀' hR] at hω
    exact le_trans (by unfold D; ring_nf; exact le_rfl : 10 * D ≤ y * sqrt (r (t n))) hω
  · refine (measureReal_mono (s₂ := ∅) ?_).trans (by simp [hη])
    intro ω hω
    have hv : remainingWeight n (stopIndex M.toSamplerData n ω (δ n)) ≤ δ n / (1 + δ n) := by
      simpa only [index,PositivePayoff.likelihood_index,RefreshSchedule.gaussian_stopIndex]
        using (weight_lt (.gaussian M) (hδ n) n ω).le
    have hv' : 0 < remainingWeight n (stopIndex M.toSamplerData n ω (δ n)) := exp_pos _
    exact (hw (le_trans hω (abs_le.mpr ⟨by linarith only [hv',ha],
      by linarith only [hv,hb,hr,hA.1]⟩))).elim

variable (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hδ hd hbig ht

/-- The sixth-power tail for supported totals controls the weight at
the first strict hit, uniformly over the tail threshold. -/
theorem band_weight_six_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ y : ℝ, 1 ≤ y →
      (runLaw M.toSamplerData n).real {ω | y * bandWidth n (t n) ≤
        |remainingWeight n (stopIndex M.toSamplerData n ω (δ n)) - r (t n)|} ≤ C / y ^ 6 := by
  obtain ⟨K,hK,hk⟩ := gaussian_band_mark_tail M
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  let C := 1 + 2 / M.evidence
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hC' := zero_lt_one.trans_le hC
  let L := 10 * sqrt C
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨B,_,hB⟩ := exists_likelihood_cut M (by norm_num : (0:ℝ) < 1/4)
  have hr := band_rank_zero M hδ hd ht
  have hA : Tendsto (fun n => C * r (t n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hr.const_mul C
  have hv : Tendsto (fun n => C * sqrt (r (t n))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero] using hr.sqrt.const_mul C
  refine ⟨5 * (K * L^6 + K),by positivity,?_⟩
  filter_upwards [hA.eventually_le_const one_pos,
    hA.eventually_le_const (show 0 < r B from exp_pos _),
    hv.eventually_le_const (by norm_num : (0:ℝ) < 1/10),
    (band_rank_large M hδ hd hbig ht).eventually_ge_atTop 1] with n han hn hsn hbn
  intro y hy
  have hy' := zero_lt_one.trans_le hy
  let A := C * r (t n)
  let η := (K * L^6 + K) / y^6
  have hp : 0 < population n := by unfold population; positivity
  have hrn : 0 < r (t n) := exp_pos _
  have ha : r (t n) ≤ A := le_mul_of_one_le_left hrn.le hC
  have hmesh : 1 / population n ≤ A := ((div_le_iff₀' hp).mpr hbn).trans ha
  have hb : 2 * (δ n / (1+δ n)) ≤ A := by
    have hu : fluidLiveMean M (t n) M.likelihood ≤ 1 :=
      (le_abs_self _).trans (abs_fluidLiveMean M (ht n).1.le (PositivePayoff.likelihood M).bounded)
    have h2 : δ n / (1+δ n) * M.evidence ≤ r (t n) := by
      rw [← crossing_fraction M (hδ n) (ht n).2]
      exact mul_le_of_le_one_right hrn.le hu
    have h3 : 2 * (δ n / (1+δ n)) ≤ 2 / M.evidence * r (t n) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hz]
      linarith only [h2]
    exact h3.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hrn.le)
  have hs : 20 * (δ n / (1+δ n)) ≤ sqrt (r (t n)) := by
    have hx := mul_le_mul_of_nonneg_right hsn (sqrt_nonneg (r (t n)))
    rw [mul_assoc,Real.mul_self_sqrt hrn.le] at hx
    unfold A at hb
    linarith only [hb,hx]
  have hcutA : SmallCutBound M n A (y * sqrt (r (t n)) / 10) η := by
    intro f hf bf hfa
    have hu := hk n A (y/L) hmesh han (by positivity) hf bf hfa
    have hscale : y / L * sqrt A = y * sqrt (r (t n)) / 10 := by
      unfold A L
      rw [sqrt_mul hC'.le]
      have : 0 < sqrt C := sqrt_pos.mpr hC'
      field_simp
    rw [hscale,div_pow,div_div_eq_mul_div] at hu
    exact hu.trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hK.le) (by positivity))
  have hcut1 : SmallCutBound M n 1 y η := by
    intro f hf bf hfa
    have hu := hk n 1 y (hmesh.trans han) le_rfl hy' hf bf hfa
    rw [sqrt_one,mul_one] at hu
    exact hu.trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))
  exact (stopped_weight_row M hδ ht n hy (by unfold η; positivity) ⟨hrn.le.trans ha,han⟩
    ha hb hs (fun x hx => (hB x (hx.trans_le hn)).le) hcutA hcut1).trans_eq
      (by unfold η; ring)

theorem band_weight_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ y : ℝ, 1 ≤ y →
      (runLaw M.toSamplerData n).real {ω | y * bandWidth n (t n) ≤
        |remainingWeight n (stopIndex M.toSamplerData n ω (δ n)) - r (t n)|} ≤ C / y ^ 3 := by
  obtain ⟨C,hC,h⟩ := band_weight_six_tail M hδ hd hbig ht
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn
  intro y hy
  exact (hn y hy).trans (div_le_div_of_nonneg_left hC.le
    (pow_pos (zero_lt_one.trans_le hy) _) (pow_le_pow_right₀ hy (by decide)))

end ParticleReview.Shrinking
