module

public import ParticleTimeTravelMesh
public import ParticleOccupancyAnnulus

/-! # Comparing very late hits to one fixed positive mesh

The first strict hit decreases when tolerance increases on the same
row. Above an exponential lower cutoff even the whole crossing time
of the reference mesh is negligible next to the delay. Thus its
negligible late second moment controls the window at larger tolerances.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ ε t s : ℕ → ℝ} {ρ p q : ℝ}

private theorem reference_delay (hε : ∀ n, 0 < ε n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * ε n) atTop (𝓝 ρ))
    (hs : ∀ n, 0 < s n ∧ remainderCentre M (s n) = ε n * deadCentre M (s n))
    (h : MeshTravelBound M ε) :
    NegligibleDelay M ε s (fun n => (population n)^(min (1/2) (peakExponent M))) := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  rcases le_or_gt (4*M.b) (d:ℝ) with hdim|hdim
  · obtain ⟨x,hx⟩ := M.minimum_zero
    have hp : peakExponent M ≤ 1/2 := (div_le_iff₀ hd).mpr (by linarith only [hdim])
    simp only [min_eq_right hp]
    exact (mesh_time_moments_iff M hx hε hr hρ hs hdim).mp
      (mesh_time_moments_of_travel M hx hε hr hρ hs hdim h)
  have hp : 1/2 ≤ peakExponent M := (le_div_iff₀ hd).mpr (by linarith only [hdim])
  have hz := mesh_tolerance_zero hρ
  simp only [min_eq_left hp]
  exact (shrinking_time_moments_iff M hε hz hs (by norm_num) le_rfl hp
    (by simpa only [sqrt_eq_rpow] using shrinking_time_raw M hdim hε hz hs)).mp
      (by simpa only [sqrt_eq_rpow] using mesh_time_gaussian_moments_of_travel M hε hr hρ hs hdim h)

private theorem reference_centre (hr : 0 < ρ)
    (hs : Tendsto (fun n => s n + log (ρ / population n)) atTop (𝓝 (-log M.evidence))) :
    ∀ᶠ n in atTop, s n ≤ 2 * population n ∧ 4 * (population n)^2 ≤ exp (population n) := by
  have ht : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [hs.eventually_le_const (lt_add_one _),
      ht.eventually_ge_atTop (-log M.evidence - log ρ),
      ((tendsto_exp_div_pow_atTop 2).comp ht).eventually_ge_atTop 4] with n hn he hh
  have hN : 0 < population n := by unfold population; positivity
  rw [log_div hr.ne' hN.ne'] at hn
  exact ⟨by linarith only [hn,he,log_le_sub_one_of_pos hN],
    (le_div_iff₀ (by positivity)).mp hh⟩

private theorem reference_window {n : ℕ} (hε : 0 < ε n) (hle : ε n ≤ δ n)
    (ht : 0 < t n) (hs : s n ≤ 2 * population n) (he : 4 * (population n)^2 ≤ exp (population n))
    (hpq : p ≤ q) (B : ℕ → ℝ) (ω : Noise M.toSamplerData n) :
    ((timeDelayWindow M δ t 1 B n).indicator
       (fun w => (population n)^p * (t n - firstHitTime M (δ n) n w)) ω)^2 ≤
      4 * ((timeDelayEvent M ε s n).indicator
       (fun w => (population n)^q * (s n - firstHitTime M (ε n) n w)) ω)^2 := by
  by_cases hw : ω ∈ timeDelayWindow M δ t 1 B n
  · have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hn := zero_lt_one.trans_le hN
    have hd : t n + 2 < firstHitTime M (δ n) n ω := hw.1
    have hk : firstHitTime M (δ n) n ω ≤ firstHitTime M (ε n) n ω :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (stopIndex_antitone M n ω hε hle)) hn.le
    have hl : 4*population n < firstHitTime M (δ n) n ω - t n := by
      have hh := hw.2.1
      rw [one_mul,abs_of_nonpos (by linarith only [hd])] at hh
      have hr : sqrt (population n) ≤ population n :=
        sqrt_le_iff.mpr ⟨hn.le,le_self_pow₀ hN (by decide)⟩
      apply (mul_lt_mul_iff_right₀ hn).mp
      linarith only [hh,he,mul_le_mul_of_nonneg_right hr
        (show 0 ≤ -(t n - firstHitTime M (δ n) n ω) by linarith only [hd])]
    have he' : s n + 2 < firstHitTime M (ε n) n ω := by linarith only [hN,hl,ht,hs,hk]
    rw [indicator_of_mem hw,indicator_of_mem (show ω ∈ timeDelayEvent M ε s n from he')]
    have hbound := mul_le_mul (rpow_le_rpow_of_exponent_le hN hpq)
      (show firstHitTime M (δ n) n ω - t n ≤ 2 * (firstHitTime M (ε n) n ω - s n) by
        linarith only [hl,ht,hs,hk])
      (by linarith only [hd]) (rpow_nonneg hn.le _)
    have hnonneg : 0 ≤ (population n)^p * (firstHitTime M (δ n) n ω - t n) :=
      mul_nonneg (by positivity) (by linarith only [hd])
    linarith only [pow_le_pow_left₀ hnonneg hbound 2]
  rw [indicator_of_notMem hw,zero_pow (by decide : 2 ≠ 0)]
  positivity

/-- Comparison on the exceptional window only. The endpoint law of the
larger tolerance is not required here. -/
theorem above_time_window_of_travel (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hlow : ∀ᶠ n in atTop, ρ ≤ population n * δ n) (ht : ∀ n, 0 < t n)
    (hp : p ≤ min (1/2) (peakExponent M))
    (h : MeshTravelBound M (fun n => ρ / population n)) (B : ℕ → ℝ) :
    Tendsto (fun n => ∫ ω, ((timeDelayWindow M δ t 1 B n).indicator
      (fun w => (population n)^p * (t n - firstHitTime M (δ n) n w)) ω)^2
        ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  let ε n := ρ / population n
  have hn (n : ℕ) : 0 < population n := by unfold population; positivity
  have hε (n) : 0 < ε n := div_pos hr (hn n)
  have hρ : Tendsto (fun n => population n * ε n) atTop (𝓝 ρ) :=
    tendsto_const_nhds.congr fun n => (mul_div_cancel₀ ρ (hn n).ne').symm
  obtain ⟨s,hs,hc,_⟩ := gaussian_stopping M hε (mesh_tolerance_zero hρ)
  obtain ⟨hi,hlim⟩ := reference_delay M hε hr hρ hs h
  have hlim' := hlim.const_mul 4
  rw [mul_zero] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  filter_upwards [hi,hlow,reference_centre M hr hc] with n hi' hlo hn'
  have hmem : MemLp (firstHitTime M (δ n) n) 2 (runLaw M.toSamplerData n) := by
    simpa using firstHitTime_memLp M (hδ n) n 2
  have hg := ((memLp_const (t n)).sub hmem).const_mul ((population n)^p)
  rw [← integral_const_mul]
  exact integral_mono (hg.indicator (measurable_timeDelayWindow M δ t 1 B n).nullMeasurableSet).integrable_sq
    (hi'.integrable_sq.const_mul 4)
    (reference_window M (hε n) ((div_le_iff₀' (hn n)).mpr hlo) (ht n) hn'.1 hn'.2 hp B)

end ParticleReview.Shrinking
