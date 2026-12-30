module

public import RankHeavyTail

/-! # Divergent physical moments on reciprocal cuts of a Lomax product

The auxiliary factor can have any probability law. A strict positive
reciprocal cut retains all sufficiently large first coordinates. On that
tail even one power has infinite mean, and weighting the square by the
reciprocal score still leaves a divergent integral.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open NestedSampling.RankPresentation

namespace ParticleReview.Intrinsic

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]

private instance lomax_prob : IsProbabilityMeasure (HeavyTail.prior.map Subtype.val) :=
  (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance

theorem lomax_tail {b : ℝ} (hb : 0 ≤ b) :
    ((HeavyTail.prior.map Subtype.val).prod ν).real {p | b < p.1} = 1 / (1+b) := by
  have he : {p : ℝ × Y | b < p.1} = Ioi b ×ˢ (univ : Set Y) := by ext; simp
  rw [he,Measure.real,Measure.prod_prod,measure_univ,mul_one,
    Measure.map_apply measurable_subtype_coe measurableSet_Ioi]
  exact HeavyTail.prior_tail hb

/-- If the first moment existed on this cut, its integral above n would
vanish. The exact tail instead gives the lower bound n/(1+n). -/
theorem lomax_not_integrableOn {a : ℝ} (ha : 0 < a) :
    ¬ IntegrableOn (fun p : ℝ × Y => max 0 p.1) {p | 1 / (1 + max 0 p.1) < a}
      ((HeavyTail.prior.map Subtype.val).prod ν) := by
  intro hi
  let μ := (HeavyTail.prior.map Subtype.val).prod ν
  let C := {p : ℝ × Y | 1 / (1 + max 0 p.1) < a}
  let E (n : ℕ) := {p : ℝ × Y | (n : ℝ) < p.1}
  have hc : MeasurableSet C :=
    measurableSet_lt (measurable_const.div (measurable_const.add
      (measurable_const.max measurable_fst))) measurable_const
  have hi' : Integrable (C.indicator (fun p => max 0 p.1)) μ := hi.integrable_indicator hc
  have ht : Tendsto (fun n : ℕ => 1 / (1 + (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have he : Tendsto (μ ∘ E) atTop (𝓝 0) := by
    apply (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mp
    exact ht.congr fun n => (lomax_tail ν (Nat.cast_nonneg n)).symm
  obtain ⟨n,hn,ha',hl⟩ := ((eventually_ge_atTop 1).and
    ((ht.eventually_lt_const ha).and ((hi'.tendsto_setIntegral_nhds_zero he).eventually_lt_const
      (show (0:ℝ) < 1/2 by norm_num)))).exists
  have hb := setIntegral_mono_on (s := E n) (integrable_const (n : ℝ)).integrableOn
    hi'.integrableOn (measurableSet_lt measurable_const measurable_fst) (fun p hp => by
      have hx : (n : ℝ) ≤ max 0 p.1 := (le_of_lt hp).trans (le_max_right _ _)
      have hp' : p ∈ C := (one_div_le_one_div_of_le (by positivity)
        (add_le_add_right hx 1)).trans_lt ha'
      rw [indicator_of_mem hp']
      exact hx)
  rw [setIntegral_const,smul_eq_mul,show μ.real (E n) = _ from lomax_tail ν (Nat.cast_nonneg n)]
    at hb
  have h := hb.trans_lt hl
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at h
  linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]

theorem lomax_not_integrableOn_sq {a : ℝ} (ha : 0 < a) :
    ¬ IntegrableOn (fun p : ℝ × Y => (max 0 p.1)^2) {p | 1 / (1 + max 0 p.1) < a}
      ((HeavyTail.prior.map Subtype.val).prod ν) := by
  intro hi
  apply lomax_not_integrableOn ν ha
  refine ((integrable_const (1 : ℝ)).add hi).mono'
    (measurable_const.max measurable_fst).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  change ‖max 0 p.1‖ ≤ 1 + (max 0 p.1)^2
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
  nlinarith [sq_nonneg (max 0 p.1 - 1)]

theorem lomax_not_integrableOn_weighted_sq {a : ℝ} (ha : 0 < a) :
    ¬ IntegrableOn (fun p : ℝ × Y => 1 / (1 + max 0 p.1) * (max 0 p.1)^2)
      {p | 1 / (1 + max 0 p.1) < a} ((HeavyTail.prior.map Subtype.val).prod ν) := by
  intro hi
  apply lomax_not_integrableOn ν ha
  refine ((integrable_const (1 : ℝ)).add hi).mono'
    (measurable_const.max measurable_fst).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  change ‖max 0 p.1‖ ≤ 1 + 1 / (1 + max 0 p.1) * (max 0 p.1)^2
  have hx : 0 ≤ max 0 p.1 := le_max_left _ _
  rw [Real.norm_eq_abs,abs_of_nonneg hx]
  field_simp
  linarith

theorem lomax_not_integrable :
    ¬ Integrable (fun p : ℝ × Y => max 0 p.1) ((HeavyTail.prior.map Subtype.val).prod ν) :=
  fun hi => lomax_not_integrableOn ν zero_lt_one hi.integrableOn

theorem lomax_not_integrable_weighted_sq :
    ¬ Integrable (fun p : ℝ × Y => 1 / (1 + max 0 p.1) * (max 0 p.1)^2)
      ((HeavyTail.prior.map Subtype.val).prod ν) :=
  fun hi => lomax_not_integrableOn_weighted_sq ν zero_lt_one hi.integrableOn

theorem lomax_not_memLp_two :
    ¬ MemLp (fun p : ℝ × Y => max 0 p.1) 2 ((HeavyTail.prior.map Subtype.val).prod ν) :=
  fun hi => lomax_not_integrableOn_sq ν zero_lt_one hi.integrable_sq.integrableOn

end ParticleReview.Intrinsic
