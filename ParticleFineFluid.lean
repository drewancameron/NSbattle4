module

public import ParticleOccupancyStopTimeLaw

/-! # The fluid log live mean on the peak scale below the mesh

Below the population mesh the fluid likelihood deficit at the exact
crossing is negligible on the scale (NR)^p with p the peak exponent.
The logarithm of the fluid live mean is comparable to the deficit
once the mean exceeds one half, so it vanishes on the same scale. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

/-- For a mean in [1/2, 1] the logarithm lies between minus twice the deficit and zero. -/
theorem log_deficit_bounds {m : ℝ} (hm : 1/2 ≤ m) (hm' : 0 ≤ 1 - m) :
    -2 * (1 - m) ≤ Real.log m ∧ Real.log m ≤ 0 := by
  have hpos : 0 < m := lt_of_lt_of_le (by norm_num) hm
  refine ⟨?_,by linarith only [Real.log_le_sub_one_of_pos hpos,hm']⟩
  have hinv : m⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hpos two_pos]
    linarith only [hm]
  have hmul : (1 - m) * m⁻¹ ≤ (1 - m) * 2 := mul_le_mul_of_nonneg_left hinv hm'
  have hid : (1 - m) * m⁻¹ = m⁻¹ - 1 := by
    rw [sub_mul,one_mul,mul_inv_cancel₀ hpos.ne']
  linarith only [Real.one_sub_inv_le_log_of_pos hpos,hmul,hid]

theorem fine_fluid (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    Tendsto (fun n => (population n * occupancyScale n (δ n))^peakExponent M *
      Real.log (fluidLiveMean M (t n) M.likelihood)) atTop (𝓝 0) := by
  obtain ⟨A,_,hb⟩ := fluid_deficit_bound M
  have ht' := centre_atTop M hδ (mesh_tolerance_zero hr) (fun n => (ht n).1)
    (fun n => (likelihood_gap_eq M _ _).mpr (ht n).2)
  have hd := submesh_fluid_deficit M hδ hr ht
  have hlow := hd.const_mul (-2)
  rw [mul_zero] at hlow
  have hev : ∀ᶠ n in atTop, -2 * (1 - fluidLiveMean M (t n) M.likelihood) ≤
      Real.log (fluidLiveMean M (t n) M.likelihood) ∧
      Real.log (fluidLiveMean M (t n) M.likelihood) ≤ 0 := by
    filter_upwards [ht'.eventually hb,hd.eventually_le_const (show (0:ℝ) < 1/2 by norm_num)]
      with n hn hsmall
    have hU : 1 ≤ population n * occupancyScale n (δ n) :=
      le_trans (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
        (population_le_occupancyNorm n (δ n))
    have hs : 1 ≤ (population n * occupancyScale n (δ n))^peakExponent M :=
      Real.one_le_rpow hU (peakExponent_pos M).le
    have hle : 1 - fluidLiveMean M (t n) M.likelihood ≤
        (population n * occupancyScale n (δ n))^peakExponent M *
          (1 - fluidLiveMean M (t n) M.likelihood) :=
      le_mul_of_one_le_left hn.1 hs
    exact log_deficit_bounds (by linarith only [hle,hsmall]) hn.1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hev] with n hn
    have hs : 0 ≤ (population n * occupancyScale n (δ n))^peakExponent M :=
      (Real.rpow_pos_of_pos (occupancyNorm_pos ..) _).le
    calc -2 * ((population n * occupancyScale n (δ n))^peakExponent M *
          (1 - fluidLiveMean M (t n) M.likelihood))
        = (population n * occupancyScale n (δ n))^peakExponent M *
          (-2 * (1 - fluidLiveMean M (t n) M.likelihood)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hn.1 hs
  · filter_upwards [hev] with n hn
    exact mul_nonpos_of_nonneg_of_nonpos
      (Real.rpow_pos_of_pos (occupancyNorm_pos ..) _).le hn.2

end ParticleReview.Shrinking
