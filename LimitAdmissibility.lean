module

public import RecordSpatialBound
public import RecordDiffuseness
public import FluidWeakEquation
public import MassCDFStability
public import Mathlib.Topology.Maps.Proper.Basic

/-! # Physical domination and continuous unit quantiles for record path limits -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NestedSampling
variable {d : ℕ}

/-- The actual row laws satisfy the endpoint test estimate with the time-specific
constants from the finite-attempt Gaussian envelope. -/
theorem recordEndpointTail_of_model (M : Model d) {t : ℝ} (ht : 0 ≤ t) :
    RecordEndpointTail M t (Real.exp t).toNNReal
      ((Real.exp t - 1) * replacementSpatialConstant M).toNNReal := by
  intro f hf hfc η hη
  have hb (x : Point d) : |f x| ≤ ‖f‖ := by simpa using f.norm_coe_le_norm x
  have he := sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)
  have htail := recordAt_spatial_tail M ht f.continuous.measurable hf hb
    (f.continuous.integrable_of_hasCompactSupport hfc) hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail
    (fun _ => bot_le) (fun n => measure_mono fun ω hw => ?_)
  simp only [Set.mem_ofPred_eq] at hw ⊢
  simpa only [Real.coe_toNNReal _ (Real.exp_pos t).le,
    Real.coe_toNNReal _ (mul_nonneg he (replacementSpatialConstant_nonneg M)), mul_assoc] using hw.le

/-- Time-specific spatial domination of every subsequential record path limit. -/
theorem ae_recordPathLimit_spatial_bound (M : Model d) {H : ℝ} (hH : 0 ≤ H) (row : ℕ → ℕ)
    (hr : Tendsto row atTop atTop) {Q : ProbabilityMeasure C(Icc 0 H, FiniteMeasure (Point d))}
    (hlim : Tendsto (fun j => recordPathLaw M (row j) H) atTop (𝓝 Q)) :
    ∀ᵐ p : C(Icc 0 H, FiniteMeasure (Point d)) ∂(Q : Measure _),
      ∀ t, (p t : Measure (Point d)) ≤ (Real.exp t).toNNReal • M.prior +
        ((Real.exp t - 1) * replacementSpatialConstant M).toNNReal • volume :=
  ae_recordPathLimit_le_time_bounds M hH _ _ (fun t => recordEndpointTail_of_model M t.2.1)
    row hr hlim

/-- A single probability-one event works for all times and all mass-coordinate levels. -/
theorem ae_recordPathLimit_diffuse (M : Model d) {H : ℝ} (hH : 0 ≤ H) (row : ℕ → ℕ)
    (hr : Tendsto row atTop atTop) {Q : ProbabilityMeasure C(Icc 0 H, FiniteMeasure (Point d))}
    (hlim : Tendsto (fun j => recordPathLaw M (row j) H) atTop (𝓝 Q)) :
    ∀ᵐ p : C(Icc 0 H, FiniteMeasure (Point d)) ∂(Q : Measure _),
      ∀ (t : Icc 0 H) (u : ℝ), (p t : Measure (Point d)) {x | M.mass x = u} = 0 :=
  ae_recordPathLimit_null_mass_levels M hH (recordEndpointTail_of_model M hH) row hr hlim

/-- Each admissible limit path has a unique continuous unit quantile, including at time zero. -/
theorem ae_recordPathLimit_continuous_quantile (M : Model d) {H : ℝ} (hH : 0 ≤ H) (row : ℕ → ℕ)
    (hr : Tendsto row atTop atTop) {Q : ProbabilityMeasure C(Icc 0 H, FiniteMeasure (Point d))}
    (hlim : Tendsto (fun j => recordPathLaw M (row j) H) atTop (𝓝 Q)) :
    ∀ᵐ p : C(Icc 0 H, FiniteMeasure (Point d)) ∂(Q : Measure _),
      ∃! q : C(Icc 0 H, Icc (0 : ℝ) 1),
        ∀ t, (p t : Measure (Point d)).real {x | M.mass x < q t} = 1 := by
  filter_upwards [ae_recordPathConstraints_of_tendsto M H row hlim,
    ae_recordPathLimit_initial M hH row hr hlim, ae_recordPathLimit_diffuse M hH row hr hlim]
    with p hpath hinit hz
  have hu (t : Icc 0 H) : ∃! a : Icc (0 : ℝ) 1,
      (p t : Measure (Point d)).real {x | M.mass x < a} = 1 := by
    let : NullSingletonClass ((p t : Measure (Point d)).map M.mass) :=
      ⟨fun u => by rw [Measure.map_apply M.continuous_mass.measurable (measurableSet_singleton u)]
                   exact hz t u⟩
    apply existsUnique_record_quantile
    rw [← hinit]
    exact hpath.2 _ t t.2.1
  choose q hq huniq using hu
  let F (z : Icc 0 H × Icc (0 : ℝ) 1) := (p z.1 : Measure (Point d)).real {x | M.mass x < z.2}
  have hc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hne : p z.1 ≠ 0 := by
      intro he
      have hm := hpath.1 z.1
      rw [he] at hm
      change (0 : ℝ) = 1 + (z.1 : ℝ) at hm
      linarith [z.1.2.1]
    exact (tendsto_mass_sublevels M (p.continuous.comp continuous_fst).continuousAt
      (continuous_subtype_val.comp continuous_snd).continuousAt hne (hz z.1 z.2)).2
  have hcont : Continuous q := by
    apply continuous_of_isClosed_graph
    convert isClosed_eq hc (continuous_const (y := (1 : ℝ))) using 1
    ext z
    change (q z.1 = z.2) ↔ F z = 1
    exact ⟨fun h => by simpa only [F, ← h] using hq z.1, fun h => (huniq z.1 _ h).symm⟩
  exact ⟨⟨q, hcont⟩, hq, fun r hrq => ContinuousMap.ext (fun t => huniq t _ (hrq t))⟩

/-- On a finite horizon the limiting unit quantile starts at one, stays uniformly
positive, and lies strictly below one at each positive time. The positive lower
bound may depend on the limit path. -/
theorem ae_recordPathLimit_quantile_bounds (M : Model d) {H : ℝ} (hH : 0 ≤ H) (row : ℕ → ℕ)
    (hr : Tendsto row atTop atTop) {Q : ProbabilityMeasure C(Icc 0 H, FiniteMeasure (Point d))}
    (hlim : Tendsto (fun j => recordPathLaw M (row j) H) atTop (𝓝 Q)) :
    ∀ᵐ p : C(Icc 0 H, FiniteMeasure (Point d)) ∂(Q : Measure _),
      ∀ q : C(Icc 0 H, Icc (0 : ℝ) 1),
        (∀ t, (p t : Measure (Point d)).real {x | M.mass x < q t} = 1) →
        (q ⟨0, le_rfl, hH⟩ : ℝ) = 1 ∧ (∃ c > 0, ∀ t, c ≤ (q t : ℝ)) ∧
        ∀ t : Icc (0 : ℝ) H, 0 < (t : ℝ) → (q t : ℝ) < 1 := by
  filter_upwards [ae_recordPathLimit_initial M hH row hr hlim,
    ae_recordPathConstraints_of_tendsto M H row hlim] with p hinit hpath
  intro q hq
  let t₀ : Icc (0 : ℝ) H := ⟨0, le_rfl, hH⟩
  let : Nonempty (Icc (0 : ℝ) H) := ⟨t₀⟩
  have hzero := hq t₀
  rw [hinit, prior_mass_cut M (q t₀).2] at hzero
  refine ⟨hzero, ?_, ?_⟩
  · obtain ⟨s, _, hs⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (continuous_subtype_val.comp q.continuous).continuousOn
    refine ⟨(q s : ℝ), lt_of_le_of_ne (q s).2.1 ?_, fun t => hs (mem_univ t)⟩
    intro he
    have hempty : {x | M.mass x < 0} = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun _ => not_lt.mpr measureReal_nonneg)
    have hu := hq s
    rw [← he, hempty] at hu
    simp at hu
  · intro t ht
    apply lt_of_le_of_ne (q t).2.2
    intro he
    have hu := hq t
    have hall : {x | M.mass x < 1} = univ := eq_univ_of_forall M.mass_lt_one
    rw [he, hall] at hu
    have hm := hpath.1 t
    rw [FiniteMeasure.measureReal_eq_coe_coeFn] at hu
    change ((p t).mass : ℝ) = 1 at hu
    linarith

end NestedSampling
