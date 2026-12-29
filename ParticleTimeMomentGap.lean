module

public import ParticleTimeMomentTail
public import ParticleModerateEndpointTime
import all ParticleLateStopGap
import all ParticleLateStopWindow

/-! # A uniform cubic tail for the live-mean correction

The weighted endpoint bound holds at all tail levels on the same row.
For a tail level y the localization cut has mass 4b + 4y²/N, where
b = δ/(1+δ). A fixed rescaling makes this cut small throughout the
range of possible deviations, since the unscaled gap is at most one.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

private theorem time_gap_unit (hδ : ∀ n, 0 < δ n) (n : ℕ) (ω : Noise M.toSamplerData n)
    (ht : 0 < t n) :
    |normalizedRemainder M δ n ω - fluidRemainder M δ t n ω| ≤ 1 := by
  let k := stopIndex M.toSamplerData n ω (δ n)
  have hd := hδ n
  have hw : remainingWeight n k ≤ δ n / (1 + δ n) := by
    simpa only [k,index,PositivePayoff.likelihood_index,RefreshSchedule.gaussian_stopIndex]
      using (weight_lt (.gaussian M) hd n ω).le
  have hu {m : ℝ} (hm : 0 < m) (hm' : m ≤ 1) :
      (1+δ n) * (remainingWeight n k * m) / δ n ∈ Icc (0:ℝ) 1 := by
    have hp : 0 < remainingWeight n k := exp_pos _
    exact ⟨by positivity,(div_le_one hd).mpr ((le_div_iff₀' (by positivity)).mp
      ((mul_le_of_le_one_right hp.le hm').trans hw))⟩
  have hX : normalizedRemainder M δ n ω ∈ Icc (0:ℝ) 1 :=
    hu (stopMean_pos M δ n ω) (by
      change liveMean M.toSamplerData n ω k M.likelihood ≤ 1
      rw [← RefreshSchedule.gaussian_liveMean]
      exact liveMean_le_one ..)
  have hY : fluidRemainder M δ t n ω ∈ Icc (0:ℝ) 1 :=
    hu (m := fluidLiveMean M (t n) M.likelihood)
      (div_pos (remainderCentre_pos M ht.le) (exp_pos _))
      ((le_abs_self _).trans (abs_fluidLiveMean M ht.le (PositivePayoff.likelihood M).bounded))
  exact abs_le.mpr ⟨by linarith only [hX.1,hY.2],by linarith only [hY.1,hX.2]⟩

private theorem time_small_gap_cut {p : ℝ} (hp : 0 < p) (hpeak : p ≤ peakExponent M) :
    ∃ c a α : ℝ, 0 < c ∧ 0 < a ∧ 0 < α ∧ 68*c*α ≤ 1 ∧ (2*α)^2 ≤ a/2 ∧
      ∀ A ∈ Ioo (0:ℝ) a, A ≤ 1 ∧ c*A^p ≤ 1/4 ∧
        ∀ x, M.mass x < A → 1 - c*A^p ≤ M.likelihood x := by
  obtain ⟨c,hc,h⟩ := peak_oscillation_power M hpeak
  have hlim : Tendsto (fun A : ℝ => c*A^p) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq,Real.zero_rpow hp.ne',mul_zero] using
      (continuousAt_id.rpow_const (Or.inr hp.le) |>.tendsto.mono_left
        (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).const_mul c
  have hu : ∀ᶠ A in 𝓝[>] (0:ℝ), A ≤ 1 ∧ c*A^p ≤ 1/4 ∧
      ∀ x, M.mass x < A → 1 - c*A^p ≤ M.likelihood x :=
    ((eventually_le_nhds one_pos).filter_mono nhdsWithin_le_nhds).and
      ((hlim.eventually_le_const (by norm_num : (0:ℝ) < 1/4)).and h)
  obtain ⟨a,ha,hcut⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hu
  change (0:ℝ) < a at ha
  let α := min (1/(68*c)) (sqrt (a/2) / 2)
  have hα : 0 < α := by unfold α; positivity
  refine ⟨c,a,α,hc,ha,hα,(le_div_iff₀' (by positivity)).mp (min_le_left ..),?_,fun _ hA => hcut hA⟩
  have hh : 2*α ≤ sqrt (a/2) := (le_div_iff₀' two_pos).mp (min_le_right ..)
  exact (pow_le_pow_left₀ (by positivity) hh 2).trans_eq (sq_sqrt (by positivity))

private theorem time_gap_row (hδ : ∀ n, 0 < δ n)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {p : ℝ} (hp' : p ≤ 1/2) (n : ℕ) (hsmall : δ n ≤ 1)
    {c α A y η : ℝ} (hc : 0 < c) (hα : 68*c*α ≤ 1)
    (hA : 0 < A) (hA1 : A ≤ 1) (hy : 0 < y)
    (hmesh : 1 / population n ≤ A) (ha : r (t n) ≤ A)
    (hh : 2 * (δ n / (1+δ n)) ≤ A)
    (hb : δ n / (1+δ n) + y * sqrt A / sqrt (population n) ≤ A)
    (hu : A/2 ≤ 2 * (δ n / (1+δ n)) + y * sqrt A / sqrt (population n))
    (hC : c*A^p ≤ 1/4) (hcut : ∀ x, M.mass x < A → 1 - c*A^p ≤ M.likelihood x)
    (hs : SmallCutBound M n A (y * sqrt A) η)
    (hr : (runLaw M.toSamplerData n).real {ω | y ≤ sqrt (population n) *
      |normalizedRemainder M δ n ω - M.evidence|} ≤ η) :
    (runLaw M.toSamplerData n).real {ω |
      y ≤ α * ((max (δ n) (1 / population n))^(1/2-p) * sqrt (population n) *
        |normalizedRemainder M δ n ω - fluidRemainder M δ t n ω|)} ≤ 4 * η := by
  have hd := hδ n
  have hweight : (max (δ n) (1 / population n))^(1/2-p) ≤ A^(1/2-p) := by
    have hδb : δ n ≤ 2 * (δ n / (1+δ n)) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      nlinarith
    exact rpow_le_rpow (hd.le.trans (le_max_left _ _))
      (max_le (hδb.trans hh) hmesh) (sub_nonneg.mpr hp')
  have hrem : (runLaw M.toSamplerData n).real {ω |
      y * sqrt A ≤ δ n / (1+δ n) * sqrt (population n) *
        |normalizedRemainder M δ n ω - M.evidence|} ≤ η := by
    refine (measureReal_mono ?_).trans hr
    intro ω hω
    have hb' : δ n / (1+δ n) ≤ sqrt A :=
      le_trans (by linarith only [hh,hA] : δ n / (1+δ n) ≤ A)
        (Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right hA.le hA1))
    apply le_of_mul_le_mul_left _ (sqrt_pos.mpr hA)
    rw [mul_comm (sqrt A) y]
    refine le_trans hω ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hb' (by positivity)
  refine (measureReal_mono ?_).trans (gaussian_stop_fluid_bound M hδ ht n
    (by positivity) ⟨hA.le,hA1⟩ ha hb (by positivity) hC hcut hs hrem)
  intro ω hω
  apply lt_of_mul_lt_mul_left _ (rpow_nonneg hA.le (1/2-p))
  have he : A^(1/2-p) * (17 * (c * A^p) * (y * sqrt A)) = A/2 * (34*c*y) := by
    rw [sqrt_eq_rpow]
    calc
      _ = (17 * c * y) * (A^(1/2-p) * A^p * A^((1:ℝ)/2)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hA,← Real.rpow_add hA,
          show (1:ℝ)/2-p+p+1/2 = 1 by ring,Real.rpow_one]
        ring
  rw [he,mul_left_comm (A^(1/2-p))]
  simp only [mem_ofPred_eq,mul_assoc] at hω
  have hlarge := mul_le_mul_of_nonneg_left hω (by positivity : (0:ℝ) ≤ 68*c)
  rw [← mul_assoc (68*c) α] at hlarge
  have hbound := (show 34*c*y < 68*c*y by linarith only [mul_pos hc hy]).trans_le
    ((hlarge.trans (mul_le_of_le_one_left (by positivity) hα)).trans
      (mul_le_mul_of_nonneg_right hweight (by positivity)))
  exact (mul_lt_mul_of_pos_left hbound (half_pos hA)).trans_le
    (mul_le_mul_of_nonneg_right hu (by positivity))


/-- The stronger weighted endpoint bound holds for every shrinking
tolerance. The threshold can depend on the population. -/
theorem time_fluidGap_weighted_tail (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2) (hpeak : p ≤ peakExponent M) :
    CubicTail (runLaw M.toSamplerData) (fun n ω =>
      (max (δ n) (1 / population n))^(1/2-p) * sqrt (population n) *
        |normalizedRemainder M δ n ω - fluidRemainder M δ t n ω|) := by
  obtain ⟨c,a,α,hc,ha,hα,hle,hbound,hcut⟩ := time_small_gap_cut M hp hpeak
  obtain ⟨C,hC,hs⟩ := gaussian_band_mark_tail M
  obtain ⟨D,hD,hr⟩ := time_remainder_tail M hδ
  let X := fun n ω => (max (δ n) (1 / population n))^(1/2-p) * sqrt (population n) *
    |normalizedRemainder M δ n ω - fluidRemainder M δ t n ω|
  suffices h : CubicTail (runLaw M.toSamplerData) (fun n ω => α * X n ω) by
    simpa only [inv_mul_cancel_left₀ hα.ne'] using h.const_mul (inv_pos.mpr hα)
  refine ⟨4 * (C+D), by positivity,?_⟩
  filter_upwards [hr,crossing_le_twice M hδ hd ht,hd.eventually_le_const one_pos,
    hd.eventually_lt_const (show 0 < a/8 by positivity)] with n hn hh hsmall hsmall'
  intro y hy
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpos := zero_lt_one.trans_le hN
  have hR := sqrt_pos.mpr hpos
  have hd' := hδ n
  have hy' := zero_lt_one.trans_le hy
  rcases le_or_gt y (α * sqrt (population n)) with hu|hu
  · let b := δ n / (1+δ n)
    have hb : 0 < b := by unfold b; positivity
    have hbd : b ≤ δ n := div_le_self hd'.le (le_add_of_nonneg_right hd'.le)
    let A := 4*b + (2*y/sqrt (population n))^2
    have hA : 0 < A := by unfold A; positivity
    have hA' : A < a := by
      have h₁ : 2*y/sqrt (population n) ≤ 2*α := (div_le_iff₀ hR).mpr (by linarith only [hu])
      have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
      unfold A
      linarith only [h₂,hbound,hbd,hsmall']
    obtain ⟨hA1,hC1,hcut'⟩ := hcut A ⟨hA,hA'⟩
    have h := mass_bounds hb hR (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hy'
    dsimp only at h
    rw [show ((1:ℝ)-1/2)⁻¹ = 2 by norm_num,Real.rpow_two,
      show (1:ℝ)-1/2 = 1/2 by norm_num,← sqrt_eq_rpow] at h
    obtain ⟨_,h2,hmesh,hb',hu'⟩ := h
    have hm : 1 / population n ≤ A := by
      have hm' : 1 ≤ sqrt (population n) * sqrt A :=
        (show 1 ≤ 2*y by linarith only [hy]).trans hmesh
      rw [← sqrt_mul hpos.le,one_le_sqrt] at hm'
      exact (div_le_iff₀' hpos).mpr hm'
    have hs' : SmallCutBound M n A (y * sqrt A) ((C + D) / y^3) := by
      intro f hf bf hfa
      refine (hs n A y hm hA1 hy' hf bf hfa).trans ?_
      exact (div_le_div_of_nonneg_left hC.le (by positivity) (pow_le_pow_right₀ hy
        (by decide : 3 ≤ 6))).trans (div_le_div_of_nonneg_right
          (le_add_of_nonneg_right hD.le) (by positivity))
    refine (time_gap_row M hδ ht hp' n hsmall hc hle hA hA1 hy' hm (hh.trans h2)
      h2 hb' hu' hC1 hcut' hs' ?_).trans_eq (by ring)
    exact (hn y hy).trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left hC.le) (by positivity))
  · refine (measureReal_mono (s₂ := ∅) ?_).trans ?_
    · intro ω hω
      have hw : (max (δ n) (1 / population n))^(1/2-p) ≤ 1 :=
        rpow_le_one (hd'.le.trans (le_max_left ..))
          (max_le hsmall ((div_le_one hpos).mpr hN)) (sub_nonneg.mpr hp')
      have hx : X n ω ≤ sqrt (population n) :=
        (mul_le_of_le_one_right (by positivity) (time_gap_unit M hδ n ω (ht n).1)).trans
          (mul_le_of_le_one_left hR.le hw)
      exact (hu.not_ge (le_trans hω (mul_le_mul_of_nonneg_left hx hα.le))).elim
    · rw [measureReal_empty]
      positivity

/-- Population power form of the same cubic tail, valid on both sides
of the population mesh and at its critical scale. -/
theorem time_fluidGap_tail (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2) (hpeak : p ≤ peakExponent M) :
    CubicTail (runLaw M.toSamplerData) (fun n ω => (population n)^p *
      |normalizedRemainder M δ n ω - fluidRemainder M δ t n ω|) :=
  (time_fluidGap_weighted_tail M hδ hd ht hp hp' hpeak).mono (Eventually.of_forall fun n _ =>
    mul_le_mul_of_nonneg_right (endpoint_floor n (δ n) hp') (abs_nonneg _))

end ParticleReview.Shrinking
