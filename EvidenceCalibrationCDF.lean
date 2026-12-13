module

public import EvidenceAuxiliaryPairs
public import EvidenceFittedQuantiles

/-! # Calibration of empirical prior masses, C1 (31)–(34) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace NestedSampling.EvidenceCalibration
open EvidenceBounds EvidenceAuxiliary
variable {d m q : ℕ}

private def below (M : Model d) (u : ℝ) : Point d → ℝ :=
  (M.mass ⁻¹' Iic u).indicator (fun _ => 1)

private theorem below_bb (M : Model d) (u : ℝ) : BB (below M u) :=
  (BB.const _).mask (M.measurable_mass measurableSet_Iic)

private theorem mean_below (M : Model d) {u : ℝ} (hu : u ∈ Icc 0 1) :
    (∫ x, below M u x ∂M.prior) = u := by
  rw [below, integral_indicator (M.measurable_mass measurableSet_Iic), setIntegral_const,
    smul_eq_mul, mul_one, ← map_measureReal_apply M.measurable_mass measurableSet_Iic,
    M.map_mass, restrict_Ioo_eq_restrict_Ioc, measureReal_def,
    Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioc_of_le hu.2, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal hu.1]

private theorem var_below (M : Model d) {u : ℝ} (hu : u ∈ Icc 0 1) :
    ProbabilityTheory.variance (below M u) M.prior ≤ 1/4 := by
  have hp : MemLp (below M u) 2 M.prior := by
    obtain ⟨C,hC⟩ := (below_bb M u).bound
    exact .of_bound (below_bb M u).meas.aestronglyMeasurable C (ae_of_all _ hC)
  have he : below M u ^ 2 = below M u := by
    ext x
    simp [below, Set.indicator]
  rw [ProbabilityTheory.variance_eq_sub hp, he, mean_below M hu]
  nlinarith [sq_nonneg (u - 1/2)]

private theorem cdf_eq (M : Model d) (u : ℝ) (X : Fin m → Point d) :
    cdf (M.mass ∘ X) u = average m (below M u) X := by
  simp [cdf, EvidenceAuxiliary.average, below, Set.indicator]

theorem cdf_chebyshev (M : Model d) (hm : 0 < m) {u t : ℝ} (hu : u ∈ Icc 0 1)
    (ht : 0 < t) :
    (Measure.pi fun _ : Fin m => M.prior).real {X | t < |cdf (M.mass ∘ X) u - u|} ≤
      (m : ℝ)⁻¹ * (1/4) / t^2 := by
  let μ := Measure.pi fun _ : Fin m => M.prior
  have hp : MemLp (EvidenceAuxiliary.average m (below M u)) 2 μ := by
    obtain ⟨C,hC⟩ := (below_bb M u).bound
    have hi (i : Fin m) : MemLp (fun X : Fin m → Point d => below M u (X i)) 2 μ :=
      .of_bound ((below_bb M u).meas.comp (measurable_pi_apply i)).aestronglyMeasurable C
        (ae_of_all _ fun X => hC (X i))
    unfold EvidenceAuxiliary.average
    simp only [div_eq_mul_inv]
    have hsum := memLp_finsetSum Finset.univ (f := fun (i : Fin m) (X : Fin m → Point d) => below M u (X i)) (fun i _ => hi i)
    exact hsum.mul_const (m : ℝ)⁻¹
  obtain ⟨he,hv⟩ := average_moments M.prior hm (below_bb M u)
  rw [mean_below M hu] at he
  have hc := ProbabilityTheory.meas_ge_le_variance_div_sq hp ht
  unfold μ at hc
  rw [he,hv] at hc
  simp only [cdf_eq]
  rw [measureReal_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (le_trans (measure_mono ?_) hc)).trans ?_
  · intro X h
    exact (show t < |average m (below M u) X - u| from h).le
  have hv0 := ProbabilityTheory.variance_nonneg (X := below M u) (μ := M.prior)
  rw [ENNReal.toReal_ofReal (by positivity)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (var_below M hu)
    (by positivity)) (by positivity)

private theorem cdf_mono (z : Fin m → ℝ) : Monotone (cdf z) := by
  intro u v huv
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (Finset.card_le_card (Finset.monotone_filter_right _
    (fun i _ h => h.trans huv)))

private theorem interpolate (hq : 0 < q) {z : Fin m → ℝ} {t : ℝ}
    (hg : ∀ j : Fin (q+1), |cdf z (j.val / (q : ℝ)) - j.val / (q : ℝ)| ≤ t)
    {u : ℝ} (hu : u ∈ Icc 0 1) : |cdf z u - u| ≤ t + 1/q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hn := mul_nonneg hu.1 hq'.le
  have hb := mul_le_of_le_one_left hq'.le hu.2
  have hlo := (abs_le.mp (hg ⟨⌊u*q⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hb)⟩)).1
  have hhi := (abs_le.mp (hg ⟨⌈u*q⌉₊, Nat.lt_succ_of_le (Nat.ceil_le.mpr hb)⟩)).2
  have hl := cdf_mono z ((div_le_iff₀ hq').mpr (Nat.floor_le hn))
  have hr := cdf_mono z ((le_div_iff₀ hq').mpr (Nat.le_ceil (u*q)))
  have hl' := (le_div_iff₀ hq').mpr (Nat.lt_floor_add_one (u*q)).le
  have hr' := div_le_div_of_nonneg_right (Nat.ceil_lt_add_one hn).le hq'.le
  rw [add_div] at hl'
  rw [add_div, mul_div_cancel_right₀ _ hq'.ne'] at hr'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- C1 (31) with the interpolation allowance. The event uses an existential
quantifier over the entire unit interval, and the bound holds for outer measure. -/
theorem cdf_grid_bound (M : Model d) (hm : 0 < m) (hq : 0 < q) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin m => M.prior).real
      {X | ∃ u ∈ Icc (0 : ℝ) 1, t + 1/q < |cdf (M.mass ∘ X) u - u|} ≤
      ((q : ℝ) + 1) / (4*m*t^2) := by
  let A (j : Fin (q+1)) := {X : Fin m → Point d |
    t < |cdf (M.mass ∘ X) (j.val / (q : ℝ)) - j.val / (q : ℝ)|}
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine (measureReal_mono (s₂ := ⋃ j, A j) ?_).trans ((measureReal_iUnion_fintype_le A).trans ?_)
  · rintro X ⟨u,hu,h⟩
    by_contra hx
    exact h.not_ge (interpolate hq (fun j => le_of_not_gt fun hj =>
      hx (mem_iUnion.mpr ⟨j,hj⟩)) hu)
  · refine (Finset.sum_le_sum (fun j _ => cdf_chebyshev M hm
      (u := j.val / (q : ℝ)) ⟨by positivity, (div_le_one hq').mpr
        (by exact_mod_cast Nat.le_of_lt_succ j.isLt)⟩ ht)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    apply le_of_eq
    field_simp

/-- C1 (32), with constant one on the right. -/
theorem cdf_rate (M : Model d) (hm : 0 < m) :
    (Measure.pi fun _ : Fin m => M.prior).real
      {X | ∃ u ∈ Icc (0 : ℝ) 1, 2 / Real.sqrt (Real.sqrt m) < |cdf (M.mass ∘ X) u - u|} ≤
      1 / Real.sqrt (Real.sqrt m) := by
  let s := Real.sqrt (Real.sqrt m)
  have hs : 0 < s := by unfold s; positivity
  have hs4 : s^4 = (m : ℝ) := by
    rw [show s^4 = (s^2)^2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have hs1 : 1 ≤ s := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    by_contra! h
    have hh := pow_lt_pow_left₀ h hs.le (show 4 ≠ 0 by decide)
    simp [hs4] at hh
    linarith
  have hq : 0 < ⌈s⌉₊ := Nat.ceil_pos.mpr hs
  refine (measureReal_mono ?_).trans ((cdf_grid_bound M hm hq (t := 1/s) (by positivity)).trans ?_)
  · rintro X ⟨u, hu, he⟩
    refine ⟨u,hu,lt_of_le_of_lt ?_ he⟩
    have hd := one_div_le_one_div_of_le hs (Nat.le_ceil s)
    change 1/s + 1/(⌈s⌉₊ : ℝ) ≤ 2/s
    rw [show (2:ℝ) = 1+1 by norm_num, add_div]
    exact add_le_add le_rfl hd
  · change ((⌈s⌉₊ : ℝ) + 1) / (4*m*(1/s)^2) ≤ 1/s
    rw [← hs4]
    field_simp
    nlinarith [Nat.ceil_lt_add_one hs.le]

open scoped Topology

theorem cdf_consistent (M : Model d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m : ℕ => (Measure.pi fun _ : Fin m => M.prior)
      {X | ∃ u ∈ Icc (0 : ℝ) 1, ε ≤ |cdf (M.mass ∘ X) u - u|}) atTop (𝓝 0) := by
  have hs : Tendsto (fun m : ℕ => Real.sqrt (Real.sqrt m)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim := ENNReal.tendsto_ofReal (Tendsto.const_div_atTop hs (1 : ℝ))
  rw [ENNReal.ofReal_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0,
    (Tendsto.const_div_atTop hs (2 : ℝ)).eventually (gt_mem_nhds hε)] with m hm he
  rw [← ofReal_measureReal (μ := Measure.pi fun _ : Fin m => M.prior)]
  apply ENNReal.ofReal_le_ofReal
  refine (measureReal_mono ?_).trans (cdf_rate M hm)
  rintro X ⟨u,hu,h⟩
  exact ⟨u,hu,lt_of_lt_of_le he h⟩

/-- The deterministic inverse estimate holds even with ties. Hence C1 (34)
holds with threshold two fourth-root units in place of three. -/
theorem fittedMass_rate (M : Model d) (hm : 0 < m) :
    (Measure.pi fun _ : Fin m => M.prior).real
      {X | ∃ a ∈ Icc (0 : ℝ) 1, 2 / Real.sqrt (Real.sqrt m) < |fittedMass M X a - a|} ≤
      1 / Real.sqrt (Real.sqrt m) := by
  refine (measureReal_mono ?_).trans (cdf_rate M hm)
  rintro X ⟨a,ha,h⟩
  by_contra hc
  exact h.not_ge (abs_fittedMass_sub_le M X hm (fun u hu =>
    le_of_not_gt fun he => hc ⟨u, hu, he⟩) ha)

/-- Uniform calibration consistency on the independent prior sample. -/
theorem fittedMass_consistent (M : Model d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m : ℕ => (Measure.pi fun _ : Fin m => M.prior)
      {X | ∃ a ∈ Icc (0 : ℝ) 1, ε ≤ |fittedMass M X a - a|}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (cdf_consistent M (half_pos hε)) (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  apply measure_mono
  rintro X ⟨a,ha,h⟩
  by_contra hc
  exact (half_lt_self hε).not_ge (le_trans h (abs_fittedMass_sub_le M X hm (fun u hu =>
    le_of_not_ge fun he => hc ⟨u, hu, he⟩) ha))

end NestedSampling.EvidenceCalibration
