module

public import ParticleLatePositiveBound
public import ParticleLateMark

/-! # Nonconstant bounded Borel marks have positive late variance

A countable increasing family of outer bands covers the prior up to
the mass-zero level. One band witnesses a positive absolute deviation.
The variance lower bound is uniform over all later horizons and over
all prior-reversible schedules.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling NestedSampling.EvidenceBounds
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
    {f : Point d → ℝ} {V : ℝ}

private theorem exists_band (hf : BB f) (hn : ¬ ∃ a : ℝ, f =ᵐ[M.prior] fun _ => a) :
    ∃ t : ℝ, 0 ≤ t ∧ 0 < ∫ x in {x | r t ≤ M.mass x},
      |f x - ∫ y, f y ∂M.prior| ∂M.prior := by
  let m := ∫ x, f x ∂M.prior
  have hi : Integrable f M.prior :=
    .of_bound hf.meas.aestronglyMeasurable _ (ae_of_all _ hf.bound.choose_spec)
  have hj : Integrable (fun x => |f x - m|) M.prior := (hi.sub (integrable_const _)).abs
  by_contra! hz
  have he (k : ℕ) : ∀ᵐ x ∂M.prior, r k ≤ M.mass x → f x = m := by
    have h0 := le_antisymm (hz k (Nat.cast_nonneg _)) (integral_nonneg fun _ => abs_nonneg _)
    have h := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg (f x - m))
      hj.integrableOn).mp h0
    have hm : MeasurableSet {x | r k ≤ M.mass x} :=
      measurableSet_le measurable_const M.measurable_mass
    filter_upwards [(ae_restrict_iff' hm).mp h] with x hx hmass
    exact sub_eq_zero.mp (abs_eq_zero.mp (hx hmass))
  have hp : ∀ᵐ x ∂M.prior, M.mass x ≠ 0 := by
    have h : M.prior (M.mass ⁻¹' {0}) = 0 := by
      rw [← Measure.map_apply M.measurable_mass (measurableSet_singleton _), M.map_mass]
      exact measure_singleton _
    simp only [ae_iff, not_not]
    exact h
  have hr : Tendsto (fun k : ℕ => r k) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  apply hn
  refine ⟨m,?_⟩
  filter_upwards [hp,ae_all_iff.mpr he] with x hx h
  obtain ⟨k,hk⟩ := (hr.eventually_lt_const (lt_of_le_of_ne ENNReal.toReal_nonneg hx.symm)).exists
  exact h k hk.le

/-- One lower bound for all sufficiently late horizons and all schedules. -/
theorem scheduledTotalVariance_lower (hf : BB f)
    (hn : ¬ ∃ a : ℝ, f =ᵐ[M.prior] fun _ => a) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ H : ℝ in atTop, ∀ S : RefreshSchedule M, S.Reversible →
      v ≤ scheduledTotalVariance S H f := by
  obtain ⟨t,ht,ha⟩ := exists_band hf hn
  let a := ∫ x in {x | r t ≤ M.mass x}, |f x - ∫ y, f y ∂M.prior| ∂M.prior
  let ε := a / (1 + 2*t)
  have hε : 0 < ε := div_pos ha (by positivity)
  have he : (1 + 2*t) * ε = a := mul_div_cancel₀ a (by positivity)
  refine ⟨ε * a / 2,half_pos (mul_pos hε ha),?_⟩
  filter_upwards [eventually_ge_atTop t] with H htH T hrev
  have h : 2*ε*a ≤ (1 + 2*t) * ε^2 + 2*scheduledTotalVariance T H f :=
    scheduledTotalVariance_band T hrev hf ht htH hε.le
  rw [sq,← mul_assoc (1 + 2*t),he] at h
  linarith only [h]

theorem lateMarkedVariance_pos (hrev : S.Reversible) (hf : BB f)
    (hn : ¬ ∃ a : ℝ, f =ᵐ[M.prior] fun _ => a)
    (hv : Tendsto (fun l : ℕ => scheduledTotalVariance S l f) atTop (𝓝 V)) : 0 < V := by
  obtain ⟨v,hv',h⟩ := scheduledTotalVariance_lower hf hn
  exact hv'.trans_le (ge_of_tendsto hv
    ((tendsto_natCast_atTop_atTop.eventually h).mono (fun _ hl => hl S hrev)))

theorem LateMarkLimits.pos {Y : ∀ n, Noise M.toSamplerData n → ℝ}
    {J : ∀ n, Noise M.toSamplerData n → ℕ} (h : LateMarkLimits S f Y J V)
    (hrev : S.Reversible) (hf : BB f) (hn : ¬ ∃ a : ℝ, f =ᵐ[M.prior] fun _ => a) :
    0 < V := lateMarkedVariance_pos S hrev hf hn h.limit

end ParticleReview.Shrinking
