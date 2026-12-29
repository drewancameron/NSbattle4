module

public import ParticleOccupancyStopScale
public import ParticleMeshRank

/-! # The strict hit and the scale of the terminal Gaussian cutoff

The extra factor beyond the population mesh is one plus the positive
part of the excess log tolerance time. The lower tail uses the strict
historical count at the hit. For bounded Nδ, the comparison time
lies before the hit on every stream for every sufficiently large row. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Shrinking

variable {d : ℕ} (M : Model d)

/-- The comparison uses the exact deletion weights, even for an
arbitrarily small tolerance. -/
theorem occupancy_before_stop (D : ℝ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ n in atTop, ∀ {ρ : ℝ}, 0 < ρ → population n * ρ ≤ D →
      ∀ ω, completed n (log (population n) + occupancyScale n ρ / 2 - b) ≤
        stopIndex M.toSamplerData n ω ρ := by
  let b := 1 + max 0 D
  have hb : 1 ≤ b := le_add_of_nonneg_right (le_max_left ..)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine ⟨b,zero_le_one.trans hb,?_⟩
  filter_upwards [(Real.tendsto_log_atTop.comp hN).eventually (eventually_ge_atTop b)]
    with n hn
  intro ρ hρ hD ω
  have hp : 0 < population n := by unfold population; positivity
  have ht : 0 ≤ log (population n) + occupancyScale n ρ / 2 - b := by
    change b ≤ log (population n) at hn
    linarith only [hn,one_le_occupancyScale n ρ]
  have hd : ρ < r (log (population n) + occupancyScale n ρ / 2 - b) := by
    have hl := Real.log_le_sub_one_of_pos (mul_pos hp hρ)
    rw [r,← Real.log_lt_iff_lt_exp hρ,occupancyScale,one_div,log_inv]
    rw [Real.log_mul hp.ne' hρ.ne'] at hl ⊢
    have hDb : D + 1 ≤ b := by unfold b; linarith [le_max_right (0:ℝ) D]
    rcases le_total 0 (-(log (population n) + log ρ)) with h|h
    · rw [max_eq_right h]
      linarith only [hb,h]
    · rw [max_eq_left h]
      linarith only [hl,hD,hDb]
  simpa only [index,PositivePayoff.likelihood_index,RefreshSchedule.gaussian_stopIndex]
    using (completed_lt_index (.gaussian M) hρ ht hd n ω).le

private theorem occupancy_full {n : ℕ} {δ a : ℝ} {ω : Noise M.toSamplerData n}
    (hq : currentMass M n ω (stopIndex M.toSamplerData n ω δ) < a / population n) :
    ω ∈ rareVisits M n (a / population n) 1 δ := by
  let k := stopIndex M.toSamplerData n ω δ
  have hn : 0 < population n := by unfold population; positivity
  have hv : 0 < remainingWeight n k := Real.exp_pos _
  obtain ⟨hc,hl⟩ := meshTotal_bridge M a n ω k
  rw [min_eq_left ((one_le_div (mul_pos hn hv)).mpr (hc.mp hq))] at hl
  refine ⟨k,le_rfl,hl.ge.trans ?_⟩
  rw [← RefreshSchedule.gaussian_liveMean M,← RefreshSchedule.gaussian_recordMean M,
    RefreshSchedule.recordMean_eq_liveMean_add_deleted]
  exact le_add_of_nonneg_right (div_nonneg
    (Finset.sum_nonneg fun _ _ => rankMark_nonneg ..) (by unfold population; positivity))

/-- Uniform lower tail at the scaled cut. The error is uniform in the
rank parameter while the cut stays within the fixed compact region. -/
theorem occupancy_lower_bound :
    ∃ D η : ℝ, 0 ≤ D ∧ 0 < η ∧ ∀ p : ℕ, 0 < p → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ {a δ : ℝ}, 0 ≤ a → a / (population n * occupancyScale n δ) ≤ r 1 →
      δ ∈ Ioo (0:ℝ) η → (runLaw M.toSamplerData n).real {ω |
        currentMass M n ω (stopIndex M.toSamplerData n ω δ) <
          a / (population n * occupancyScale n δ)} ≤
        C / Real.sqrt (population n)^p + D * a := by
  obtain ⟨D,η,hD,hη,h⟩ := gaussian_rare_stopped_bound M
  refine ⟨D,η,hD,hη,fun p hp => ?_⟩
  obtain ⟨C,hC,hc⟩ := h p hp
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with n hn
  intro a δ ha hb hδ
  have hN : 0 < population n := by unfold population; positivity
  have hR := occupancyScale_pos n δ
  have he := hn ⟨by positivity,hb⟩ (show (1:ℝ) ∈ Ioc (0:ℝ) 1 from ⟨one_pos,le_rfl⟩) hδ
  rw [mul_one,← occupancyScale,show population n * (a / (population n * occupancyScale n δ)) *
      occupancyScale n δ = a by field_simp] at he
  refine (measureReal_mono ?_).trans he
  intro ω hω
  rw [mul_comm (population n),← div_div] at hω ⊢
  exact occupancy_full M hω

theorem occupancy_lower {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) <
        a / (population n * occupancyScale n (δ n))} ≤ η := by
  obtain ⟨D,ε,hD,hε,h⟩ := occupancy_lower_bound M
  obtain ⟨C,_,hc⟩ := h 1 one_pos
  let a := η / 2 / (D + 1)
  have ha : 0 < a := by unfold a; positivity
  have hDa : D * a ≤ η / 2 := by
    apply (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ha.le).trans_eq
    exact mul_div_cancel₀ _ (by positivity)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine ⟨a,ha,?_⟩
  filter_upwards [hc,hd.eventually_lt_const hε,
    (hN.const_div_atTop a).eventually_lt_const (show 0 < r 1 from Real.exp_pos _),
    ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop C).eventually_lt_const (half_pos hη)]
    with n hn hδ' hl hu
  have hp : 0 < population n := by unfold population; positivity
  have hb := (div_le_div_of_nonneg_left ha.le hp
    (le_mul_of_one_le_right hp.le (one_le_occupancyScale n (δ n)))).trans hl.le
  have he := hn ha.le hb ⟨hδ n,hδ'⟩
  rw [pow_one] at he
  exact he.trans ((add_le_add hu.le hDa).trans_eq (add_halves η))

end ParticleReview.Shrinking
