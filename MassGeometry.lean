module

public import Challenge

/-! # Ordering the mass coordinate by attained potential levels -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace NestedSampling.Model
variable {d : ℕ}

/-- Every nonempty open set has positive prior mass in the smooth model. -/
instance prior_isOpenPosMeasure (M : Model d) : M.prior.IsOpenPosMeasure := by
  have hac : (volume : Measure (Point d)) ≪ M.prior :=
    withDensity_absolutelyContinuous' M.p_smooth.continuous.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (M.p_pos x)).ne')
  exact hac.isOpenPosMeasure

/-- The open shell between two attained, strictly ordered potential levels has positive
prior mass, so its endpoints have strictly ordered mass coordinates. -/
theorem mass_lt_iff_potential_lt (M : Model d) (x y : Point d) :
    M.mass x < M.mass y ↔ M.V x < M.V y := by
  let sublevel (u : Point d) := {w | M.V w ≤ M.V u}
  have nested {u v : Point d} (h : M.V u ≤ M.V v) : sublevel u ⊆ sublevel v :=
    fun _ hw => hw.trans h
  change M.prior.real (sublevel x) < M.prior.real (sublevel y) ↔ _
  constructor
  · intro h
    exact lt_of_not_ge fun hle => h.not_ge (measureReal_mono (nested hle))
  · intro h
    have hV := M.V_smooth.continuous
    let shell := M.V ⁻¹' Set.Ioo (M.V x) (M.V y)
    obtain ⟨v, hxv, hvy⟩ := exists_between h
    obtain ⟨w, hw⟩ := intermediate_value_univ x y hV ⟨hxv.le, hvy.le⟩
    have hne : shell.Nonempty := ⟨w, hxv.trans_eq hw.symm, hw.trans_lt hvy⟩
    have hpos : 0 < M.prior.real shell :=
      ENNReal.toReal_pos ((isOpen_Ioo.preimage hV).measure_ne_zero M.prior hne) (measure_ne_top _ _)
    have hsub : shell ⊆ sublevel y \ sublevel x := fun _ hw => ⟨hw.2.le, hw.1.not_ge⟩
    have hdiff := hpos.trans_le (measureReal_mono hsub)
    rw [measureReal_sdiff (nested h.le) (measurableSet_le hV.measurable measurable_const)] at hdiff
    exact sub_pos.mp hdiff

/-- For every pair of physical positions, a higher likelihood is exactly a lower mass. -/
theorem likelihood_lt_iff_mass_lt (M : Model d) (x y : Point d) :
    M.likelihood x < M.likelihood y ↔ M.mass y < M.mass x := by
  rw [mass_lt_iff_potential_lt, likelihood, likelihood, Real.exp_lt_exp, neg_lt_neg_iff,
    Real.rpow_lt_rpow_iff (div_nonneg (M.V_nonneg y) (by norm_num))
      (div_nonneg (M.V_nonneg x) (by norm_num)) M.b_pos,
    div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]

end NestedSampling.Model
