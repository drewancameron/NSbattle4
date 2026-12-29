module

public import ParticleTimeMomentEntry
public import ParticleTimeMomentGap
public import ParticleOccupancyStopTimeDeficit
import all ParticleTimeMomentPeak
import ParticleFineDeficit
import CutoffDynamics

/-! # Cubic tails for the live correction on the finer scale

Combine the two-block clearance estimate with the peak power. For
the actual stopping time only scales up to the square root of the
population enter. This keeps every active threshold inside the
range of the quantitative occupancy bound.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t L : ℕ → ℝ}

/-- A moment estimate at the scale of the smaller of the two
normalizations in the submesh time law. -/
theorem time_fineMean_tail (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (hp : peakExponent M ≤ 1/2)
    (hL : ∀ n, 0 < L n) (hroot : ∀ᶠ n in atTop, L n ≤ sqrt (population n))
    (hpeakL : ∀ᶠ n in atTop, L n ≤ (population n * occupancyScale n (δ n))^peakExponent M) :
    CubicTail (runLaw M.toSamplerData) (fun n ω => L n * |stopMean M δ n ω - 1|) := by
  obtain ⟨C,hC,h⟩ := time_occupancy_tail M hδ 1 (hρ.eventually_le_const one_pos)
  obtain ⟨c,hc,hcut⟩ := peak_all_cuts M (peakExponent_pos M) le_rfl
  let B := c + 1
  have hB : 0 < B := by unfold B; positivity
  let X := fun n ω => L n * |stopMean M δ n ω - 1|
  suffices hh : CubicTail (runLaw M.toSamplerData) (fun n ω => B⁻¹ * X n ω) by
    simpa only [mul_inv_cancel_left₀ hB.ne'] using hh.const_mul hB
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hroot,hpeakL] with n hn hr hl
  intro y hy
  have hy' := zero_lt_one.trans_le hy
  have hLn := hL n
  have hu (ω) : stopMean M δ n ω ≤ 1 := by
    unfold stopMean
    rw [← RefreshSchedule.gaussian_liveMean]
    exact liveMean_le_one ..
  rcases le_or_gt y (sqrt (population n)) with hsmall|hlarge
  · refine (measureReal_mono ?_).trans (hn y hy hsmall)
    intro ω hω
    by_contra he
    let k := stopIndex M.toSamplerData n ω (δ n)
    let R := population n * occupancyScale n (δ n)
    have hR : 0 < R := occupancyNorm_pos ..
    have hm : currentMass M n ω k < y^2 / R := lt_of_not_ge he
    have hv : 1 - c * (y^2/R)^peakExponent M ≤ stopMean M δ n ω :=
      le_liveMean _ n k ω M.likelihood fun i => hcut _ (by positivity) _
        ((mass_live_le_currentMass M n ω k i).trans_lt hm)
    have ha : |stopMean M δ n ω - 1| ≤ c * (y^2/R)^peakExponent M := by
      rw [abs_of_nonpos (sub_nonpos.mpr (hu ω))]
      linarith only [hv]
    have hX : X n ω ≤ c*y := by
      calc
        _ ≤ R^peakExponent M * (c * (y^2/R)^peakExponent M) :=
          mul_le_mul hl ha (abs_nonneg _) (by positivity)
        _ = c * (y^2)^peakExponent M := by rw [Real.div_rpow (sq_nonneg _) hR.le]; field_simp
        _ ≤ c * y := by
          apply mul_le_mul_of_nonneg_left _ hc.le
          refine (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hy) hp).trans_eq ?_
          rw [← sqrt_eq_rpow,sqrt_sq hy'.le]
    have hbad := (le_inv_mul_iff₀ hB).mp hω
    unfold B at hbad
    linarith only [hX,hbad,hy']
  · refine (measureReal_mono (s₂ := ∅) ?_).trans ?_
    · intro ω hω
      have ha : |stopMean M δ n ω - 1| ≤ 1 := by
        rw [abs_of_nonpos (sub_nonpos.mpr (hu ω))]
        linarith only [stopMean_pos M δ n ω]
      have hx : X n ω ≤ sqrt (population n) :=
        (mul_le_of_le_one_right hLn.le ha).trans hr
      have hbad := (le_inv_mul_iff₀ hB).mp hω
      unfold B at hbad
      exfalso
      linarith only [hx,hlarge,hbad,mul_pos hc hy']
    · rw [measureReal_empty]
      positivity


private theorem time_gap_means (hδ : ∀ n, 0 < δ n) (t : ℕ → ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) :
    |normalizedRemainder M δ n ω - fluidRemainder M δ t n ω| ≤
      |stopMean M δ n ω - 1| + |fluidLiveMean M (t n) M.likelihood - 1| := by
  let k := stopIndex M.toSamplerData n ω (δ n)
  let b := δ n / (1 + δ n)
  have hd := hδ n
  have hb : 0 < b := by unfold b; positivity
  have hw : remainingWeight n k ≤ b := by
    simpa only [k,b,index,PositivePayoff.likelihood_index,RefreshSchedule.gaussian_stopIndex]
      using (weight_lt (.gaussian M) hd n ω).le
  have he : normalizedRemainder M δ n ω - fluidRemainder M δ t n ω =
      remainingWeight n k / b * (stopMean M δ n ω - fluidLiveMean M (t n) M.likelihood) := by
    change (1 + δ n) * (remainingWeight n k * stopMean M δ n ω) / δ n - _ = _
    unfold fluidRemainder b k
    field_simp
  rw [he,abs_mul,abs_of_pos (div_pos (show 0 < remainingWeight n k from exp_pos _) hb)]
  refine (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hb).mpr hw)).trans ?_
  rw [abs_sub_comm (fluidLiveMean ..) 1]
  exact abs_sub_le ..

/-- No lower bound on the speed at which Nδ goes to zero is required.
This includes every dimension and allows either contribution to dominate. -/
theorem time_fineGap_tail (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hL : ∀ n, 0 < L n) (hroot : ∀ᶠ n in atTop, L n ≤ sqrt (population n))
    (hpeakL : ∀ᶠ n in atTop, L n ≤ (population n * occupancyScale n (δ n))^peakExponent M) :
    CubicTail (runLaw M.toSamplerData) (fun n ω => L n *
      |normalizedRemainder M δ n ω - fluidRemainder M δ t n ω|) := by
  rcases le_total (1/2) (peakExponent M) with hp|hp
  · have hh := time_fluidGap_tail M hδ (mesh_tolerance_zero hρ) ht (by norm_num) le_rfl hp
    refine hh.mono ?_
    filter_upwards [hroot] with n hn ω
    rw [← sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right hn (abs_nonneg _)
  have hs := time_fineMean_tail M hδ hρ hp hL hroot hpeakL
  have hf : CubicTail (runLaw M.toSamplerData) (fun n _ =>
      L n * |fluidLiveMean M (t n) M.likelihood - 1|) := by
    refine CubicTail.of_bound one_pos ?_
    have hu := (submesh_fluid_deficit M hδ hρ ht).abs
    rw [abs_zero] at hu
    filter_upwards [hpeakL,hu.eventually_le_const one_pos] with n hl hn _
    rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos (occupancyNorm_pos ..) _),
      abs_sub_comm] at hn
    exact (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans hn
  refine (hs.add hf).mono (Eventually.of_forall fun n ω => ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (time_gap_means M hδ t n ω) (hL n).le

end ParticleReview.Shrinking
