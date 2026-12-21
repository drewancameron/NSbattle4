module

public import SpatialEnvelope
import AngularTrace
import FluidUniqueness

/-! # E2. Uniform Gaussian proposals into a rare terminal set

Every strict mass cut at level at least one lies in one compact potential
sublevel. On that set the prior density has a strictly positive lower bound.
The translated Gaussian density bound is independent of the current seed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
namespace ParticleReview

variable {d : ℕ}

private theorem rare_density_lower (M : Model d) :
    ∃ c : ℝ, 0 < c ∧ ∀ y, M.mass y < r 1 → c ≤ M.p y := by
  have h : r 1 ∈ Ioo 0 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr zero_lt_one)⟩
  let v := M.energyMassIso.symm ⟨r 1,h⟩
  have he : M.sublevelCDF v = r 1 :=
    (M.energyMassIso_apply v).symm.trans (congrArg Subtype.val (M.energyMassIso.apply_symm_apply _))
  obtain ⟨K,hK,hsub⟩ := Filter.mem_cocompact.mp
    (M.tendsto_potential_cocompact (Ici_mem_atTop (v:ℝ)))
  have hin (y) (hy : M.mass y < r 1) : y ∈ K := by
    by_contra hn
    exact hy.not_ge (he.symm.le.trans
      (M.monotone_sublevelCDF (show (v:ℝ) ≤ M.V y from hsub hn)))
  obtain ⟨m,hm⟩ := M.minimum_zero
  have hne : K.Nonempty := ⟨m,hin m (((M.mass_eq_zero_iff m).mpr hm).trans_lt h.1)⟩
  obtain ⟨y,_,hy⟩ := hK.exists_isMinOn hne M.p_smooth.continuous.continuousOn
  exact ⟨M.p y, M.p_pos y, fun z hz => hy (hin z hz)⟩

/-- E2's proposal bound for every seed and every nonnegative bounded terminal
test. The constant works simultaneously for all levels at least one. -/
theorem rareProposal_bound (M : Model d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 1 ≤ b → ∀ B : ℝ, 0 ≤ B →
      ∀ f : Point d → ℝ, Measurable f → (∀ y, f y ∈ Icc 0 B) →
      (∀ y, r b ≤ M.mass y → f y = 0) → ∀ x : Point d,
      (∫ e, f (x+e) ∂M.proposal) ≤ C * (B * r b) := by
  obtain ⟨c,hc,hp⟩ := rare_density_lower M
  let Q := (M.toSamplerData.proposalDensityBound : ℝ)
  have hQ : 0 ≤ Q := NNReal.coe_nonneg _
  refine ⟨Q / c, div_nonneg hQ hc.le, ?_⟩
  intro b hb B hB f hf hfb hzero x
  let S := {y | M.mass y < r b}
  have hS : MeasurableSet S := measurableSet_lt M.measurable_mass measurable_const
  have hr : r b ≤ r 1 := Real.exp_le_exp.mpr (neg_le_neg hb)
  have hπ : (∫ y, S.indicator M.p y) = r b := by
    rw [integral_indicator hS, ← prior_mass_cut M
      (show r b ∈ Icc 0 1 from ⟨(Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans hb))⟩)]
    change _ = (volume.withDensity (fun y => ENNReal.ofReal (M.p y))).real S
    rw [withDensity_real_apply _ hS, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun y => (M.p_pos y).le) M.p_smooth.continuous.aestronglyMeasurable]
  have hi := (M.integrable_priorDensity.indicator hS).const_mul (B / c)
  have hle (y) : f y ≤ B / c * S.indicator M.p y := by
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
      exact (hfb y).2.trans ((div_mul_cancel₀ B hc.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left (hp y (lt_of_lt_of_le hy hr)) (div_nonneg hB hc.le)))
    · rw [indicator_of_notMem hy, hzero y (le_of_not_gt hy), mul_zero]
  have hfi : Integrable f volume := hi.mono' hf.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hfb y).1]; exact hle y)
  calc
    _ ≤ Q * ∫ y, f y :=
      M.toSamplerData.integral_translated_proposal_le hf (fun y => (hfb y).1) hfi x
    _ ≤ Q * ∫ y, B / c * S.indicator M.p y :=
      mul_le_mul_of_nonneg_left (integral_mono hfi hi hle) hQ
    _ = _ := by rw [integral_const_mul,hπ]; ring

end ParticleReview
