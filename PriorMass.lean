module

public import PotentialLevels
public import Mathlib.Probability.CDF

/-! # The mass coordinate under the prior -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter

namespace NestedSampling.Model

variable {d : ℕ}

/-- The prior probability of the closed potential sublevel at a real threshold. -/
def sublevelCDF (M : Model d) (v : ℝ) : ℝ :=
  M.prior.real {x | M.V x ≤ v}

theorem monotone_sublevelCDF (M : Model d) : Monotone M.sublevelCDF :=
  fun _ _ h => measureReal_mono (fun _ hx => hx.trans h)

theorem measurable_sublevelCDF (M : Model d) : Measurable M.sublevelCDF :=
  M.monotone_sublevelCDF.measurable

theorem measurable_mass (M : Model d) : Measurable M.mass :=
  M.measurable_sublevelCDF.comp M.V_smooth.continuous.measurable

private theorem continuous_cdf_of_nullSingleton (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : Continuous (cdf μ) := by
  refine continuous_iff_continuousAt.mpr fun v => ?_
  rw [(cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim, (cdf μ).rightLim_eq]
  have h := (cdf μ).measure_singleton v
  rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at h
  exact le_antisymm ((cdf μ).mono.leftLim_le le_rfl) h

/-- The probability integral transform for a continuous real CDF. For a threshold
below one, its nonempty sublevel is a closed half-line, even if the CDF has plateaus. -/
private theorem map_cdf_of_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hF : Continuous (cdf μ)) :
    μ.map (cdf μ) = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [restrict_Ioo_eq_restrict_Ioc]
  refine Measure.ext_of_Iic _ _ fun u => ?_
  rw [Measure.map_apply hF.measurable measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic]
  by_cases hu : u < 1
  · rw [Iic_inter_Ioc_of_le hu.le, Real.volume_Ioc, sub_zero]
    obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hu)).exists
    let s := (cdf μ) ⁻¹' Iic u
    change μ s = ENNReal.ofReal u
    rcases s.eq_empty_or_nonempty with he | hne
    · have hu0 : u ≤ 0 := by
        by_contra! hpos
        obtain ⟨x, hx⟩ := ((tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hpos)).exists
        exact (show s.Nonempty from ⟨x, hx.le⟩).ne_empty he
      simp [he, ENNReal.ofReal_of_nonpos hu0]
    · have hbounded : BddAbove s :=
        ⟨b, fun x hx => le_of_not_ge fun hbx => hb.not_ge (((cdf μ).mono hbx).trans hx)⟩
      have hmax := (isClosed_Iic.preimage hF).isGreatest_csSup hne hbounded
      have hs : s = Iic (sSup s) :=
        Set.ext fun x => ⟨fun hx => hmax.2 hx, fun hx => ((cdf μ).mono hx).trans hmax.1⟩
      obtain ⟨x, hx⟩ := intermediate_value_univ (sSup s) b hF ⟨hmax.1, hb.le⟩
      have hval : cdf μ (sSup s) = u :=
        le_antisymm hmax.1 (hx ▸ (cdf μ).mono (hmax.2 (show x ∈ s from hx.le)))
      rw [hs, ← ofReal_cdf, hval]
  · have hu' : 1 ≤ u := le_of_not_gt hu
    have hpre : (cdf μ) ⁻¹' Iic u = univ := eq_univ_of_forall fun x => (cdf_le_one μ x).trans hu'
    rw [hpre, measure_univ, inter_eq_right.mpr (fun x hx => hx.2.trans hu'), Real.volume_Ioc]
    simp

/-- The potential CDF agrees at every threshold with the CDF of its pushforward law. -/
theorem sublevelCDF_eq_cdf (M : Model d) :
    M.sublevelCDF = cdf (M.prior.map M.V) := by
  have hV := M.V_smooth.continuous.measurable
  funext v
  rw [cdf_eq_real, map_measureReal_apply hV measurableSet_Iic]
  rfl

theorem continuous_sublevelCDF (M : Model d) :
    Continuous M.sublevelCDF := by
  let := M.noAtoms_potentialLaw
  rw [M.sublevelCDF_eq_cdf]
  exact continuous_cdf_of_nullSingleton _

theorem continuous_mass (M : Model d) :
    Continuous M.mass :=
  M.continuous_sublevelCDF.comp M.V_smooth.continuous

/-- The mass of a prior draw is uniform on the open unit interval. -/
theorem map_mass (M : Model d) :
    M.prior.map M.mass = volume.restrict (Ioo (0 : ℝ) 1) := by
  have hV := M.V_smooth.continuous.measurable
  change M.prior.map (M.sublevelCDF ∘ M.V) = _
  rw [← Measure.map_map M.measurable_sublevelCDF hV, M.sublevelCDF_eq_cdf]
  exact map_cdf_of_continuous _ (M.sublevelCDF_eq_cdf ▸ M.continuous_sublevelCDF)

/-- Every physical point leaves positive prior mass above its potential. -/
theorem mass_lt_one (M : Model d) (x : Point d) : M.mass x < 1 := by
  obtain ⟨y, hy⟩ := M.exists_potential_gt x
  exact ((M.mass_lt_iff_potential_lt x y).mpr hy).trans_le
    (show M.mass y ≤ 1 from measureReal_le_one)

/-- The zero mass coordinate is attained exactly at the minimum potential level. -/
theorem mass_eq_zero_iff (M : Model d) (x : Point d) : M.mass x = 0 ↔ M.V x = 0 := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := M.minimum_zero
    apply le_antisymm _ (M.V_nonneg x)
    by_contra! hpos
    have hlt := (M.mass_lt_iff_potential_lt y x).mpr (hy.trans_lt hpos)
    exact hlt.not_ge (hx ▸ ENNReal.toReal_nonneg)
  · intro hx
    have hset : {y | M.V y ≤ M.V x} = {y | M.V y = 0} := by
      rw [hx]
      exact Set.ext fun y => ⟨fun h => le_antisymm h (M.V_nonneg y), fun h => h.le⟩
    simp [mass, hset, M.prior_potential_level]

end NestedSampling.Model
