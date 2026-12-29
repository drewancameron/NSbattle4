module

public import ParticleBandOffset
public import ParticleBandTail
public import ParticleLateLaw
public import ParticleBandResponseStep

/-! # Deterministic levels asymptotic to the crossing rank -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t a : ℕ → ℝ}

theorem band_relative_level (ha : Tendsto (fun n => a n / r (t n)) atTop (𝓝 1)) :
    ∀ᶠ n in atTop, a n ∈ Ioc (0:ℝ) (2 * r (t n)) := by
  filter_upwards [ha.eventually_const_lt zero_lt_one,
    ha.eventually_le_const (by norm_num : (1:ℝ) < 2)] with n h₁ h₂
  have hr : 0 < r (t n) := exp_pos _
  exact ⟨by simpa using (lt_div_iff₀ hr).mp h₁,(div_le_iff₀ hr).mp h₂⟩

theorem band_normalization (x : Point d)
    (ha : Tendsto (fun n => a n / r (t n)) atTop (𝓝 1)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ n in atTop,
      |1 - bandDamping M x J / sqrt (a n / r (t n))| < ε := by
  filter_upwards [Metric.tendsto_nhds.mp (band_damping_one M x) _ (half_pos he)] with J hJ
  have h := tendsto_const_nhds (x := bandDamping M x J) |>.div ha.sqrt
    (by norm_num : sqrt 1 ≠ 0)
  rw [sqrt_one,div_one] at h
  filter_upwards [Metric.tendsto_nhds.mp h _ (half_pos he)] with n hn
  rw [← dist_eq,dist_comm]
  exact (dist_triangle _ (bandDamping M x J) _).trans_lt
    ((add_lt_add hn hJ).trans_eq (add_halves ε))

theorem band_normalization_eq (x : Point d) (J n : ℕ) (s y : ℝ) {b : ℝ} (hb : 0 < b) :
    bandDamping M x J * (population n * y) / sqrt (population n * b) =
      bandDamping M x J / sqrt (b / r s) * (y / bandWidth n s) := by
  have hn : 0 < population n := by unfold population; positivity
  have hr : 0 < r s := exp_pos _
  rw [bandWidth,sqrt_div hr.le,sqrt_div hb.le,sqrt_mul hn.le]
  field_simp
  rw [sq_sqrt hn.le]; ring

variable (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hδ hd hbig ht

theorem band_offset_ratio (D : ℝ) :
    Tendsto (fun n => (r (t n) + D * bandWidth n (t n)) / r (t n)) atTop (𝓝 1) := by
  have h := (band_offset_relative M hδ hd hbig ht D).const_add 1
  rw [add_zero] at h
  refine h.congr fun n => ?_
  rw [add_div,div_self (show 0 < r (t n) from exp_pos _).ne']

theorem band_level_limits (ha : Tendsto (fun n => a n / r (t n)) atTop (𝓝 1)) :
    Tendsto a atTop (𝓝 0) ∧ Tendsto (fun n => population n * a n) atTop atTop := by
  have h := ha.mul (band_rank_zero M hδ hd ht)
  rw [mul_zero] at h
  have hr (n) : r (t n) ≠ 0 := (exp_pos _).ne'
  refine ⟨h.congr (fun n => div_mul_cancel₀ _ (hr n)),?_⟩
  apply tendsto_atTop_mono' _ _ ((band_rank_large M hδ hd hbig ht).atTop_mul_const
    (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [ha.eventually_const_le (by norm_num : (1:ℝ)/2 < 1)] with n hn
  rw [mul_assoc,mul_comm (r (t n))]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (show 0 < r (t n) from exp_pos _)).mp hn)
    (by unfold population; positivity)

theorem band_stop_increment (ha : Tendsto (fun n => a n / r (t n)) atTop (𝓝 1))
    {ε η : ℝ} (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | ε * bandWidth n (t n) ≤
        |gridTotal (.gaussian M) (rankMark M (a n)) n ω (stopIndex M.toSamplerData n ω (δ n)) -
          gridTotal (.gaussian M) (rankMark M (a n)) n ω (completed n J)|} ≤ η := by
  filter_upwards [band_late_increment M hδ hd hbig ht he hη] with J hJ
  filter_upwards [hJ,band_relative_level ha,gaussian_late_stop M hδ hd J] with n hn hav hk
  refine (measureReal_mono ?_).trans (hn _ hav)
  exact fun ω hω => ⟨_,hk ω,hω⟩

end ParticleReview.Shrinking
