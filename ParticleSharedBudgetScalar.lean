module

public import ParticleSharedSampler
public import ParticleSliceQuantile
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Integrated cost of the seed vote at the seed's own rank

Under an atomless conditional rank law the strict conditional mass evaluated
at the seed is uniform. Split its moment integral at 1/(m+1), using the
unit bound below and the reciprocal mass bound above. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.Shared

theorem hold_mem (m : ℕ) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    Pool.hold m q ∈ Icc (0:ℝ) 1 :=
  ⟨(pow_nonneg (sub_nonneg.mpr hq.2) m).trans (Pool.hold_bounds m hq).1,
    (Pool.hold_bounds m hq).2⟩

theorem continuous_hold (m : ℕ) : Continuous (Pool.hold m) := by
  unfold Pool.hold
  fun_prop

theorem hold_antitone (m : ℕ) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    Pool.hold m b ≤ Pool.hold m a := by
  unfold Pool.hold
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ =>
    pow_le_pow_left₀ (sub_nonneg.mpr hb) (sub_le_sub_left hab _) _) (by positivity)

theorem hold_uniform_lp (m : ℕ) {p : ℝ} (hp : 1 < p) :
    (∫ t, Pool.hold m t ^ p ∂unitDraw) ≤ (1 + 1 / (p-1)) / ((m : ℝ)+1) := by
  let c := 1 / ((m : ℝ) + 1)
  have hc : 0 < c := by unfold c; positivity
  have hc1 : c ≤ 1 := by unfold c; exact div_le_self zero_le_one (by simp)
  have hp0 : 0 ≤ p := zero_le_one.trans hp.le
  have hf : Continuous (fun t => Pool.hold m t ^ p) :=
    (continuous_hold m).rpow_const (fun _ => Or.inr hp0)
  have lo : (∫ t in Ioc 0 c, Pool.hold m t ^ p) ≤ c := by
    refine (setIntegral_mono_on (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (integrableOn_const (measure_Ioc_lt_top.ne)) measurableSet_Ioc
      (g := fun _ => (1:ℝ)) ?_).trans_eq ?_
    · intro t ht
      have hh := hold_mem m (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1.le,ht.2.trans hc1⟩)
      exact Real.rpow_le_one hh.1 hh.2 hp0
    · rw [setIntegral_const, Real.volume_real_Ioc, sub_zero,max_eq_left hc.le,smul_eq_mul,mul_one]
  have hi : (∫ t in Ioc c 1, Pool.hold m t ^ p) ≤ c / (p-1) := by
    have hneg : -p < -1 := neg_lt_neg hp
    have hg : IntegrableOn (fun t => c ^ p * t ^ (-p)) (Ioi c) :=
      (integrableOn_Ioi_rpow_of_lt hneg hc).const_mul _
    refine (setIntegral_mono_on (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hg.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc ?_).trans ?_
    · intro t ht
      have ht0 := hc.trans ht.1
      have hq : t ∈ Icc (0:ℝ) 1 := ⟨ht0.le,ht.2⟩
      have hh : Pool.hold m t ≤ c / t :=
        (le_div_iff₀' ht0).mpr (Pool.hold_mass_le m hq)
      rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, ← Real.div_rpow hc.le ht0.le]
      exact Real.rpow_le_rpow (hold_mem m hq).1 hh hp0
    refine (setIntegral_mono_set hg ?_ (ae_of_all _ fun _ h => h.1)).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg (hc.trans ht).le _)
    rw [integral_const_mul,integral_Ioi_rpow_of_lt hneg hc,← mul_div_assoc,mul_neg,
      ← Real.rpow_add hc,add_neg_cancel_left,Real.rpow_one,show -p + 1 = -(p-1) by ring,
      neg_div_neg_eq]
  unfold unitDraw
  rw [← integral_Ioc_eq_integral_Ioo,← Ioc_union_Ioc_eq_Ioc hc.le hc1,
    setIntegral_union (disjoint_left.mpr fun _ h1 h2 => h2.1.not_ge h1.2)
      measurableSet_Ioc (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
  refine (add_le_add lo hi).trans_eq ?_
  unfold c
  ring

theorem hold_section_lp {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (m : ℕ) {p : ℝ} (hp : 1 < p)
    {z : X → ℝ} (hz : Measurable z) [NullSingletonClass (μ.map z)] :
    (∫ x, Pool.hold m (Pool.mass μ z (z x)) ^ p ∂μ) ≤ (1 + 1 / (p-1)) / ((m : ℝ)+1) := by
  have h := hold_uniform_lp m hp
  rw [← Slice.cdf_uniform μ hz,integral_map
    ((Slice.cdf_mono μ z).measurable.comp hz).aemeasurable
    (((continuous_hold m).measurable.pow_const p).aestronglyMeasurable)] at h
  simpa only [Function.comp_apply, mass_eq μ hz,Slice.cdf] using h

end ParticleReview.Shared
