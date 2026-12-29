module

public import ParticleBandGeometry
public import ParticleBandLength

/-! # Equal-volume rank strips on opposite sides of the cutoff band

A deterministic strip starts at a signed number of band widths from
the exact crossing rank. Its length fixes the entrance budget. Above
the population mesh this length is negligible even relative to a
single band width. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- The left endpoint belongs to the strip and the right endpoint does not. -/
def bandStrip (δ t w : ℕ → ℝ) (τ : ℝ) (n : ℕ) : Set (Point d) :=
  let a := r (t n) + w n * bandWidth n (t n)
  M.mass ⁻¹' Ico a (a + τ / (population n * log (1 / δ n)))

theorem measurable_bandStrip (δ t w : ℕ → ℝ) (τ : ℝ) (n : ℕ) :
    MeasurableSet (bandStrip M δ t w τ n) :=
  M.measurable_mass measurableSet_Ico

theorem bandStrip_upper (δ t w : ℕ → ℝ) (τ : ℝ) (n : ℕ) (x : Point d)
    (hx : x ∈ bandStrip M δ t w τ n) :
    r (t n) + w n * bandWidth n (t n) ≤ M.mass x := hx.1

variable {δ t w : ℕ → ℝ} {τ : ℝ}

theorem bandStrip_relative_neg
    (hw' : Tendsto (fun n => w n * bandWidth n (t n) / r (t n)) atTop (𝓝 0)) :
    Tendsto (fun n => (-w) n * bandWidth n (t n) / r (t n)) atTop (𝓝 0) := by
  simpa only [Pi.neg_apply,neg_mul,neg_div,neg_zero] using hw'.neg

variable (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hδ hd hbig ht

/-- The strip length is negligible relative to the band width. -/
theorem bandStrip_width (τ : ℝ) :
    Tendsto (fun n => τ / (population n * log (1 / δ n)) / bandWidth n (t n))
      atTop (𝓝 0) := by
  have h := (Real.tendsto_sqrt_atTop.comp (band_rank_large M hδ hd hbig ht)).atTop_mul_atTop₀
    (occupancy_log hδ hd)
  apply (h.const_div_atTop τ).congr
  intro n
  have hN : 0 < population n := by unfold population; positivity
  have hr : 0 < r (t n) := exp_pos _
  have he : sqrt (population n * r (t n)) = population n * bandWidth n (t n) := by
    have hw := bandWidth_pos n (t n)
    refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_
    rw [mul_pow,bandWidth,Real.sq_sqrt (by positivity)]
    field_simp
  rw [Function.comp_apply,he]
  ring

/-- A strip starting far enough below the cut remains strictly below
the halfway level. No restriction on the magnitude of w is needed. -/
theorem bandStrip_lower (hw : Tendsto w atTop atTop) (τ : ℝ) :
    ∀ᶠ n in atTop, ∀ x ∈ bandStrip M δ t (-w) τ n,
      M.mass x < r (t n) - w n / 2 * bandWidth n (t n) := by
  filter_upwards [(bandStrip_width M hδ hd hbig ht τ).eventually_lt_const one_pos,
    hw.eventually_ge_atTop 2] with n hn hw' x hx
  have h := (div_lt_one (bandWidth_pos n (t n))).mp hn
  have hh := mul_le_mul_of_nonneg_right hw' (bandWidth_pos n (t n)).le
  refine lt_trans hx.2 ?_
  rw [Pi.neg_apply,neg_mul]
  linarith only [h,hh]

variable (hw' : Tendsto (fun n => w n * bandWidth n (t n) / r (t n)) atTop (𝓝 0))
include hw'

private theorem bandStrip_range (τ : ℝ) :
    ∀ᶠ n in atTop, 0 < r (t n) + w n * bandWidth n (t n) ∧
      r (t n) + w n * bandWidth n (t n) + τ / (population n * log (1 / δ n)) <
        2 * r (t n) := by
  have h := band_relative (band_rank_large M hδ hd hbig ht)
  filter_upwards [hw'.eventually_const_lt (show (-1:ℝ) < 0 by norm_num),
    hw'.eventually_lt_const (half_pos one_pos),h.eventually_lt_const (half_pos one_pos),
    (bandStrip_width M hδ hd hbig ht τ).eventually_lt_const one_pos] with n hl hu hs hb
  have hr : 0 < r (t n) := exp_pos _
  rw [lt_div_iff₀ hr] at hl
  rw [div_lt_iff₀ hr] at hu hs
  rw [div_lt_one (bandWidth_pos n (t n))] at hb
  constructor <;> linarith only [hl,hu,hs,hb]

/-- Signed offsets negligible relative to the cut keep the entire strip
inside the strict rank cut at twice the deterministic rank. -/
theorem bandStrip_support (τ : ℝ) :
    ∀ᶠ n in atTop, ∀ x ∈ bandStrip M δ t w τ n, M.mass x < 2 * r (t n) := by
  filter_upwards [bandStrip_range M hδ hd hbig ht hw' τ] with n hn x hx
  exact hx.2.trans hn.2

/-- Exact prior mass, including for signed displacements changing with n. -/
theorem bandStrip_mass (hτ : 0 < τ) :
    ∀ᶠ n in atTop, M.prior.real (bandStrip M δ t w τ n) =
      τ / (population n * log (1 / δ n)) := by
  filter_upwards [bandStrip_range M hδ hd hbig ht hw' τ,
    (band_rank_zero M hδ hd ht).eventually_lt_const (half_pos one_pos),
    (band_length_large hδ hd).eventually_gt_atTop 0] with n hn hr hL
  let a := r (t n) + w n * bandWidth n (t n)
  let b := τ / (population n * log (1 / δ n))
  have hs : Ico a (a+b) ⊆ Ioo (0:ℝ) 1 := fun _ hz =>
    ⟨hn.1.trans_le hz.1,hz.2.trans (hn.2.trans (by linarith only [hr]))⟩
  change M.prior.real (M.mass ⁻¹' Ico a (a+b)) = b
  rw [← map_measureReal_apply M.measurable_mass measurableSet_Ico,M.map_mass,
    measureReal_restrict_apply measurableSet_Ico,inter_eq_self_of_subset_left hs,
    Real.volume_real_Ico,add_sub_cancel_left,max_eq_left (div_pos hτ hL).le]

/-- Equal entrance budget on either side, exactly on every sufficiently late row. -/
theorem bandStrip_budget (hτ : 0 < τ) :
    ∀ᶠ n in atTop, population n * M.prior.real (bandStrip M δ t w τ n) *
      log (1 / δ n) = τ := by
  filter_upwards [bandStrip_mass M hδ hd hbig ht hw' hτ,
    (band_length_large hδ hd).eventually_gt_atTop 0] with n hn hL
  rw [hn,mul_right_comm, mul_div_cancel₀ _ hL.ne']

end ParticleReview.Shrinking
