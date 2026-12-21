module

public import CutoffTimeStrip
public import ShellConsequences
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Function.Jacobian

/-! # Almost-everywhere shell derivatives for fixed bounded Borel tests (G4.48) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology Interval
namespace NestedSampling
variable {d : ℕ}

/-- The primitive uses strict cuts. The endpoints of the shell integral have zero volume. -/
theorem prior_cut_eq_intervalIntegral_tau (M : Model d) {f : Point d → ℝ}
    (hf : Measurable f) (hi : Integrable f M.prior) {a : ℝ} (ha : a ∈ Ioo 0 1) :
    (∫ x, cutTest M a f x ∂M.prior) = ∫ z in (0:ℝ)..a, tau M z f := by
  change (∫ x, (M.mass ⁻¹' Iio a).indicator f x ∂M.prior) = _
  rw [integral_indicator (measurableSet_Iio.preimage M.measurable_mass),
    setIntegral_prior_eq_tau M measurableSet_Iio hf hi,
    ← integral_indicator (measurableSet_Iio.preimage measurable_subtype_coe)]
  have he := integral_subtype_comap (μ := volume) (s := Ioo (0:ℝ) 1)
    measurableSet_Ioo ((Iio a).indicator (fun z => tau M z f))
  refine he.trans ?_
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    inter_comm, Ioo_inter_Iio, min_eq_right ha.2.le, intervalIntegral.integral_of_le ha.1.le,
    integral_Ioc_eq_integral_Ioo]

/-- Disintegration and Lebesgue differentiation identify the physical trace at almost
every mass. The exceptional set may depend on the chosen test. -/
theorem ae_hasDerivAt_prior_cut_mass (M : Model d) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    ∀ᵐ a ∂volume, a ∈ Ioo (0:ℝ) 1 →
      HasDerivAt (fun b => ∫ x, cutTest M b f x ∂M.prior) (tau M a f) a := by
  have hi : Integrable f M.prior := .of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  have ht : IntervalIntegrable (fun z => tau M z f) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      integrableOn_Ioc_iff_integrableOn_Ioo, integrableOn_iff_comap_subtypeVal measurableSet_Ioo]
    let μ := volume.comap (Subtype.val : Ioo (0:ℝ) 1 → ℝ)
    have : IsFiniteMeasure μ := ⟨by
      rw [show μ univ = volume (Ioo (0:ℝ) 1) by
        unfold μ; rw [comap_subtype_coe_apply measurableSet_Ioo]; rw [image_univ, Subtype.range_val] ]
      exact measure_Ioo_lt_top⟩
    obtain ⟨m, hm⟩ := M.minimum_zero
    have hτ : Measurable (fun z : Ioo (0:ℝ) 1 => tau M z f) := by
      simp_rw [M.tau_eq_massAngularTrace hm]
      exact M.measurable_massAngularTrace hm measurable_id (f := fun _ => f)
        (hf.comp measurable_snd)
    exact Integrable.of_bound (μ := μ) hτ.aestronglyMeasurable B (ae_of_all _ fun z =>
      abs_tau_le_of_unit M (surface_unit_of_model M z z.2) hb)
  filter_upwards [ht.ae_hasDerivAt_integral] with a h ha
  rw [uIcc_of_le zero_le_one] at h
  apply (h (Ioo_subset_Icc_self ha) 0 (left_mem_Icc.mpr zero_le_one)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ha.1 ha.2] with b hba
  exact prior_cut_eq_intervalIntegral_tau M hf hi hba

/-- Pull the null exceptional set back through the clock using differentiability of
the inverse clock on the interior mass interval. -/
theorem ae_hasDerivAt_prior_cut (M : Model d) (H : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 H),
      HasDerivAt (fun a => ∫ x, cutTest M a f x ∂M.prior) (tau M (r s) f) (r s) := by
  let S := {a : ℝ | ¬ (a ∈ Ioo (0:ℝ) 1 →
    HasDerivAt (fun b => ∫ x, cutTest M b f x ∂M.prior) (tau M a f) a)}
  have hS : volume S = 0 := ae_iff.mp (ae_hasDerivAt_prior_cut_mass M hf hb)
  have hd : DifferentiableOn ℝ (fun a => -log a) S := by
    intro a ha
    have hpos : a ∈ Ioo (0:ℝ) 1 := Classical.byContradiction fun h => ha fun ha => (h ha).elim
    exact (Real.differentiableAt_log hpos.1.ne').neg.differentiableWithinAt
  have hn := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hS
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
  refine measure_mono_null ?_ hn
  intro s hs
  have hs' : s ∈ Ioo 0 H := Classical.byContradiction fun h => hs fun hs => (h hs).elim
  refine ⟨r s, fun h => hs fun _ => h ⟨exp_pos _, exp_lt_one_iff.mpr (neg_neg_of_pos hs'.1)⟩, ?_⟩
  simp [r]

end NestedSampling
