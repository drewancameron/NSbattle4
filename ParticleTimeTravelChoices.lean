module

public import ParticleTimeTravelErrors
public import ParticleTimeTravelAggregate

/-! # Deterministic scale choices for positive mesh epochs

The remaining input is a one-epoch construction for fixed constants
in the midpoint tube and conditional stopping estimates.
-/

@[expose] public section
noncomputable section
open Real Filter NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

theorem time_travel_choices {C D : ℝ} (hC : 0 < C) (hD : 1 ≤ D) :
    ∀ᶠ n in atTop, let N := population n
      let R := timeTravelRadius M.T n
      let l := 2*timeTravelHalf M.T n
      let u := timeTravelGapScale M C n
      let γ := exp (-(D*N))
      let L := timeTravelRatio M C n
      0 < l ∧ 0 ≤ R ∧ 0 < u ∧ 0 < γ ∧ 8*R ≤ L*u ∧ 1 ≤ L ∧
      (l:ℝ) ≤ exp (D*N) ∧ R ≤ exp (D*N) ∧ u⁻¹ ≤ exp (D*N) ∧ γ⁻¹ ≤ exp (D*N) := by
  have ht : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [time_travel_length M.T,time_travel_ratio_large M hC,
    time_travel_ratio_power M C 1,time_travel_log_power 1 (M.T+2),
    time_travel_log_power 1 (M.T+4),
    ((tendsto_exp_div_pow_atTop 2).comp ht).eventually_ge_atTop 4]
    with n hl hlarge hratio hk hR he
  have hN : 0 < population n := by unfold population; positivity
  have hu := timeTravelGapScale_pos M hC n
  have hE : exp (population n) ≤ exp (D*population n) :=
    exp_le_exp.mpr (le_mul_of_one_le_left hN.le hD)
  have hn : population n ≤ exp (D*population n) :=
    le_trans (le_add_of_nonneg_right zero_le_one) ((add_one_le_exp _).trans hE)
  rw [pow_one] at hratio
  rw [one_mul] at hk hR
  refine ⟨hl.1,(timeTravelRadius_pos ..).le,hu,exp_pos _,?_,hlarge.1,?_,
    hR.trans hn,hlarge.2.trans (hratio.trans hn),?_⟩
  · exact (div_mul_cancel₀ _ hu.ne').ge
  · have h : 4 ≤ exp (population n) / (population n)^2 := he
    refine hl.2.trans ((mul_le_mul_of_nonneg_left hk (by positivity :
      0 ≤ 4*population n)).trans ?_)
    rw [mul_assoc,← pow_two]
    exact ((le_div_iff₀ (by positivity)).mp h).trans hE
  · rw [exp_neg,inv_inv]

/-- The one-epoch construction at the stated radius and separation
suffices for all deterministic requirements of MeshTravelSteps. -/
theorem meshTravelSteps_of_epoch {δ : ℕ → ℝ} {C D : ℝ} (hC : 0 < C) (hD : 1 ≤ D)
    (h : ∀ᶠ n in atTop, Nonempty (TravelEpoch M (δ n) n
      (2*timeTravelHalf M.T n) (timeTravelRadius M.T n) (timeTravelGapScale M C n)
      (exp (-(D*population n))))) :
    MeshTravelSteps M δ := by
  refine ⟨D,hD,timeTravelRatio M C,time_travel_ratio_power M C,?_⟩
  filter_upwards [time_travel_choices M hC hD,h] with n hn he
  obtain ⟨hl,hR,hu,hγ,hgap,hL,h₁,h₂,h₃,h₄⟩ := hn
  exact ⟨_,_,_,_,hl,hR,hu,hγ,hgap,hL,h₁,h₂,h₃,h₄,he⟩

end ParticleReview.Shrinking
