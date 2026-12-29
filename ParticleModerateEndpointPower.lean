module

public import ParticleModerateEndpointTime

/-! # Consequences for powers of the population

Above the population mesh the extra factor in the normalization diverges
if the peak exponent is strictly below one half. In that regime the pure
population power gives convergence to zero in probability. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

theorem shrinking_time_power_tight_of_bound (hs : EndpointSmallCut M)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      B ≤ (population n)^(min (1/2) (peakExponent M)) *
        |t n - firstHitTime M (δ n) n ω|} ≤ η := by
  have hp : 0 < min (1/2) (peakExponent M) := lt_min (by norm_num) (peakExponent_pos M)
  obtain ⟨B,hB,hb⟩ := shrinking_time_endpoint_of_bound M hs hp (min_le_left ..)
    (min_le_right ..) hδ hd ht hη
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with n hn
  refine (measureReal_mono ?_).trans hn
  exact fun _ hω => le_trans hω (mul_le_mul_of_nonneg_right
    (endpoint_floor n (δ n) (min_le_left ..)) (abs_nonneg _))

theorem shrinking_time_endpoint_vanish_of_bound (hs : EndpointSmallCut M)
    (hp : peakExponent M < 1/2) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ (population n)^(peakExponent M) * |t n - firstHitTime M (δ n) n ω|})
      atTop (𝓝 0) := by
  let E := fun n => {ω | ε ≤ (population n)^(peakExponent M) *
    |t n - firstHitTime M (δ n) n ω|}
  suffices h : Tendsto (fun n => (runLaw M.toSamplerData n).real (E n)) atTop (𝓝 0) by
    have hh := ENNReal.tendsto_ofReal h
    rw [ENNReal.ofReal_zero] at hh
    exact hh.congr fun _ => ofReal_measureReal
  have hx : Tendsto (fun n => max (population n * δ n) 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_left ..) hbig
  have ha := (tendsto_rpow_atTop (sub_pos.mpr hp)).comp hx
  apply tendsto_order.mpr
  refine ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le measureReal_nonneg,?_⟩
  intro η hη
  obtain ⟨B,hB,hb⟩ := shrinking_time_endpoint_of_bound M hs (peakExponent_pos M)
    hp.le le_rfl hδ hd ht (half_pos hη)
  filter_upwards [hb,ha.eventually (eventually_ge_atTop (B/ε))] with n hn hlarge
  refine (measureReal_mono ?_).trans_lt (hn.trans_lt (half_lt_self hη))
  intro ω hω
  simp only [Set.mem_ofPred_eq,endpoint_factor,mul_assoc]
  exact ((div_le_iff₀ hε).mp hlarge).trans
    (mul_le_mul_of_nonneg_left hω (rpow_nonneg (zero_le_one.trans (le_max_right ..)) _))

end ParticleReview.Shrinking
