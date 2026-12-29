module

public import ParticleOccupancySufficient

/-! # Two regimes of the moving-set criterion

When the log inverse tolerance divided by the extra scale diverges, it
suffices to check the opportunity for entrance at each fixed inner cut.
When the ratio stays bounded, the missing volume must vanish on the
scale of each cut. At the exact mesh the extra scale is constant. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Real Filter Topology Set
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {D : ℕ → Set (Point d)}

private theorem scale_product (n : ℕ) (p δ : ℝ) :
    population n * occupancyScale n δ * p * (log (1 / δ) / occupancyScale n δ) =
      population n * p * log (1 / δ) := by
  have hr := occupancyScale_pos n δ
  field_simp

/-- In the diverging-ratio regime, the criterion is equivalent to
divergence of the entrance opportunity in every scaled strict cut. -/
theorem occupancy_condition_large (hD : ∀ n, MeasurableSet (D n))
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hX : Tendsto (fun n => log (1 / δ n) / occupancyScale n (δ n)) atTop atTop) :
    OccupancyCondition M δ D ↔ ∀ a : ℝ, 0 < a → ModeLarge M δ (occupancyInside M δ D a) := by
  constructor
  · intro h a ha
    refine tendsto_atTop.2 fun K => ?_
    filter_upwards [occupancy_choice M hD hδ hd h ha ha (show 0 < max K 1 from
      zero_lt_one.trans_le (le_max_right ..)) one_pos,occupancy_volume M δ hD ha,
      (hX.const_mul_atTop ha).eventually (eventually_ge_atTop (K+1))] with n hc hv hx
    rcases hc with hi|ho
    · exact (le_max_left ..).trans hi
    rw [← hv.2.2,add_mul,scale_product,scale_product] at hx
    linarith only [ho,hx]
  intro h a ha
  apply occupancy_vanish (a := a) (fun n => mul_nonneg (occupancyNorm_pos ..).le measureReal_nonneg)
  · exact (h a ha).eventually (eventually_ge_atTop 0)
  · filter_upwards [occupancy_volume M δ hD ha] with n hv
    exact (le_add_of_nonneg_left (mul_nonneg (occupancyNorm_pos ..).le measureReal_nonneg)).trans_eq
      hv.2.2
  intro η K _ _
  filter_upwards [(h a ha).eventually (eventually_gt_atTop K)] with n hn _
  exact hn

/-- A bounded ratio forces the scaled missing volume to tend to zero.
The exponential in the criterion is then bounded below for each cut. -/
theorem occupancy_condition_full (hD : ∀ n, MeasurableSet (D n))
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    {B : ℝ} (hX : ∀ᶠ n in atTop, log (1 / δ n) / occupancyScale n (δ n) ≤ B) :
    OccupancyCondition M δ D ↔ ∀ a : ℝ, 0 < a → Tendsto (fun n =>
      population n * occupancyScale n (δ n) * M.prior.real (occupancyOutside M δ D a n))
      atTop (𝓝 0) := by
  have hL := (occupancy_log hδ hd).eventually (eventually_ge_atTop 0)
  constructor
  · intro h a ha
    have ht := (h a ha).mul_const (exp (a*B))
    rw [zero_mul] at ht
    refine squeeze_zero' (.of_forall fun n =>
      mul_nonneg (occupancyNorm_pos ..).le measureReal_nonneg) ?_ ht
    filter_upwards [occupancy_volume M δ hD ha,hL,hX] with n hv hl hx
    have hi : population n * occupancyScale n (δ n) *
        M.prior.real (occupancyInside M δ D a n) ≤ a :=
      (le_add_of_nonneg_right (mul_nonneg (occupancyNorm_pos ..).le measureReal_nonneg)).trans_eq
        hv.2.2
    have hz := mul_le_mul hi hx (div_nonneg hl (occupancyScale_pos ..).le) ha.le
    rw [scale_product] at hz
    rw [mul_assoc _ (exp _) (exp _),← exp_add]
    exact le_mul_of_one_le_right (mul_nonneg (occupancyNorm_pos ..).le measureReal_nonneg)
      (one_le_exp_iff.mpr (by linarith only [hz]))
  intro h a ha
  refine squeeze_zero' (.of_forall fun n => mul_nonneg
    (mul_nonneg (occupancyNorm_pos ..).le measureReal_nonneg) (exp_nonneg _)) ?_ (h a ha)
  filter_upwards [hL] with n hl
  exact mul_le_of_le_one_right (mul_nonneg (occupancyNorm_pos ..).le measureReal_nonneg)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg
      (mul_nonneg (by unfold population; positivity) measureReal_nonneg) hl)))

/-- Enlarging a moving set preserves divergence of its entrance opportunity. -/
theorem ModeLarge.mono {M : Model d} {A : ℕ → Set (Point d)} (h : ModeLarge M δ A)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hs : ∀ᶠ n in atTop, A n ⊆ D n) : ModeLarge M δ D := by
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [h.eventually (eventually_ge_atTop K),hs,
    (occupancy_log hδ hd).eventually (eventually_ge_atTop 0)] with n hn he hl
  exact hn.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (measureReal_mono he) (by unfold population; positivity)) hl)

/-- If the tolerance is eventually at least ρ/N for some positive ρ,
the extra scale is bounded. Testing every cut of rank a/N is equivalent
to testing every cut with the extra factor. -/
theorem occupancy_condition_of_lower (hD : ∀ n, MeasurableSet (D n))
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) {ρ : ℝ} (hρ : 0 < ρ)
    (hlower : ∀ᶠ n in atTop, ρ ≤ population n * δ n) :
    OccupancyCondition M δ D ↔ ∀ a : ℝ, 0 < a →
      ModeLarge M δ (fun n => D n ∩ {x | M.mass x < a / population n}) := by
  let R := 1 + max 0 (log (1 / ρ))
  have hR : 0 < R := by unfold R; positivity
  have hs : ∀ᶠ n in atTop, occupancyScale n (δ n) ≤ R := by
    filter_upwards [hlower] with n hn
    exact add_le_add le_rfl (max_le_max le_rfl (log_le_log
      (one_div_pos.mpr (hρ.trans_le hn)) (one_div_le_one_div_of_le hρ hn)))
  have hL := occupancy_log hδ hd
  have hX : Tendsto (fun n => log (1 / δ n) / occupancyScale n (δ n)) atTop atTop := by
    refine tendsto_atTop.2 fun K => ?_
    filter_upwards [hs,(hL.atTop_div_const hR).eventually (eventually_ge_atTop K),
      hL.eventually (eventually_ge_atTop 0)] with n hn hk hl
    exact hk.trans (div_le_div_of_nonneg_left hl (occupancyScale_pos ..) hn)
  rw [occupancy_condition_large M hD hδ hd hX]
  constructor
  · intro h a ha
    apply (h a ha).mono hδ hd
    exact .of_forall fun n x hx => ⟨hx.1,lt_of_lt_of_le hx.2 (div_le_div_of_nonneg_left
      ha.le (by unfold population; positivity) (population_le_occupancyNorm n (δ n)))⟩
  intro h a ha
  apply (h (a/R) (div_pos ha hR)).mono hδ hd
  filter_upwards [hs] with n hn x hx
  refine ⟨hx.1,?_⟩
  change M.mass x < a / (population n * occupancyScale n (δ n))
  apply lt_of_lt_of_le (show M.mass x < a / R / population n from hx.2)
  rw [div_right_comm,div_div]
  exact div_le_div_of_nonneg_left ha.le (occupancyNorm_pos ..)
    (mul_le_mul_of_nonneg_left hn (by unfold population; positivity))

/-- At tolerance ρ/N the constant extra factor can be absorbed in the
level a, leaving the strict inner cuts of rank a/N. -/
theorem occupancy_condition_mesh (hD : ∀ n, MeasurableSet (D n)) {ρ : ℝ} (hρ : 0 < ρ) :
    OccupancyCondition M (fun n => ρ / population n) D ↔
      ∀ a : ℝ, 0 < a → ModeLarge M (fun n => ρ / population n)
        (fun n => D n ∩ {x | M.mass x < a / population n}) := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  exact occupancy_condition_of_lower M hD (fun n => div_pos hρ (by unfold population; positivity))
    (hN.const_div_atTop ρ) hρ (.of_forall fun n =>
      (mul_div_cancel₀ ρ (show population n ≠ 0 by unfold population; positivity)).ge)

end ParticleReview.Shrinking
