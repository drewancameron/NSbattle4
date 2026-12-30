module

public import ParticleSliceRepresentation

/-! # Mixing a locally represented update with a full strict redraw

On each band bounded away from zero, put finitely many independent
prior attempts before the represented update. A continuous activation
probability makes the chance that all attempts fail exactly 1-p.
After a success, strict-cut invariance of the remaining list preserves
the conditional prior. This argument also covers initial boundary seeds.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
namespace ParticleReview.Shared
open Slice

variable {X : Type} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {z f : X → ℝ} {a B p c d : ℝ}

/-- Select the probability of success per attempt by the intermediate
value theorem. The probability must fit even at the bottom of the band. -/
private theorem success_prob (hc : 0 < c) (hp : 0 ≤ p) (hp1 : p < 1) :
    ∃ (k : ℕ) (d : ℝ), 0 ≤ d ∧ d ≤ c ∧ (1-d)^k = 1-p := by
  let r := max 0 (1-c)
  have hr : r < 1 := max_lt zero_lt_one (sub_lt_self _ hc)
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_left _ _) hr).eventually
    (gt_mem_nhds (sub_pos.mpr hp1))).exists
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hr.le
    (continuous_id.pow k).continuousOn (show 1-p ∈ Icc (r^k) ((1:ℝ)^k) from
      ⟨hk.le,by rw [one_pow]; exact sub_le_self _ hp⟩)
  refine ⟨k,1-s,sub_nonneg.mpr hs.2,?_,?_⟩
  · linarith [(le_max_right (0:ℝ) (1-c)).trans hs.1]
  rw [sub_sub_cancel]
  exact he

private def attempt (π : Measure X) [IsProbabilityMeasure π]
    (hc : 0 < c) (hd : 0 ≤ d) (hdc : d ≤ c) : Stage π where
  K := Kernel.const X π
  markov := inferInstance
  rev := Pool.const_reversible π
  prob t := ⟨d / max c t,div_nonneg hd (hc.le.trans (le_max_left _ _)),
    (div_le_one (hc.trans_le (le_max_left _ _))).mpr (hdc.trans (le_max_left _ _))⟩
  continuous := (continuous_const.div (continuous_const.max continuous_id)
    (fun t => (hc.trans_le (le_max_left c t)).ne')).subtype_mk _

private theorem strict_attempt (hz : Measurable z) (hu : π.map z = unitDraw)
    (ha : 0 < a) (ha1 : a ≤ 1) (hf : Measurable f) (hb : ∀ y, |f y| ≤ B) (x : X) :
    (∫ y, f (if z y < a then y else x) ∂π) =
      (∫ y in {y | z y < a}, f y ∂π) + (1-a) * f x := by
  let A := {y | z y < a}
  have hA : MeasurableSet A := measurableSet_lt hz measurable_const
  have hm : π.real A = a := by
    change π.real (z ⁻¹' Iio a) = _
    rw [measureReal_def,← Measure.map_apply hz measurableSet_Iio,hu,
      Mix.coin_true ⟨a,ha.le,ha1⟩,ENNReal.toReal_ofReal ha.le]
  have hi : Integrable f π := Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  have he (y : X) : f (if z y < a then y else x) =
      A.indicator (fun y => f y - f x) y + f x := by
    by_cases hy : z y < a <;> simp [A,hy]
  simp_rw [he]
  have hj : Integrable (fun y => f y - f x) π := hi.sub (integrable_const _)
  rw [integral_add (hj.indicator hA) (integrable_const _),
    integral_indicator hA,integral_sub hi.integrableOn (integrable_const _),
    setIntegral_const,hm,smul_eq_mul,integral_const,probReal_univ,one_smul]
  ring

private theorem attempt_before (hz : Measurable z) (hu : π.map z = unitDraw)
    (hc : 0 < c) (hd : 0 ≤ d) (hdc : d ≤ c) (ha : c ≤ a) (ha1 : a ≤ 1)
    (l : List (Stage π)) (hf : Measurable f) (hb : ∀ y, |f y| ≤ B) (x : X) :
    applyList z a (attempt π hc hd hdc :: l) f x =
      (1-d) * applyList z a l f x + d * (∫ y, f y ∂Slice.exact π z a x) := by
  have ha0 := hc.trans_le ha
  have hm : π {y | z y < a} = ENNReal.ofReal a := by
    change π (z ⁻¹' Iio a) = _
    rw [← Measure.map_apply hz measurableSet_Iio, hu, Mix.coin_true ⟨a,ha0.le,ha1⟩]
  have ht := properties hz a l hf hb
  change (attempt π hc hd hdc).op z a (applyList z a l f) x = _
  rw [Stage.op_eq _ hz a ht.1 ht.2]
  simp only [attempt,Kernel.const_apply,max_eq_right ha]
  rw [strict_attempt hz hu ha0 ha1 ht.1 ht.2,applyList_invariant hz a l hf hb,
    exact_pos (hm.trans_ne (ENNReal.ofReal_pos.mpr ha0).ne'),ProbabilityTheory.cond,
    integral_smul_measure,hm, ENNReal.toReal_inv, ENNReal.toReal_ofReal ha0.le, smul_eq_mul]
  field_simp
  ring

private theorem repeat_before (hz : Measurable z) (hu : π.map z = unitDraw)
    (hc : 0 < c) (hd : 0 ≤ d) (hdc : d ≤ c) (ha : c ≤ a) (ha1 : a ≤ 1)
    (k : ℕ) (l : List (Stage π)) (hf : Measurable f) (hb : ∀ y, |f y| ≤ B) (x : X) :
    applyList z a (List.replicate k (attempt π hc hd hdc) ++ l) f x =
      (1-d)^k * applyList z a l f x + (1-(1-d)^k) * (∫ y, f y ∂Slice.exact π z a x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,attempt_before hz hu hc hd hdc ha ha1 _ hf hb,
      ih,pow_succ]
    ring

/-- Mixing with a fixed probability below one of redrawing
from the full prior conditioned on the strict cut
preserves local representability, with one list for the whole band. -/
theorem represent_mix {J F : ℝ → X → ℝ → X} (hz : Measurable z) (hu : π.map z = unitDraw)
    (hj : Representable π z J) (hp : 0 ≤ p) (hp1 : p < 1)
    (hmix : ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ x, z x ≤ a → ∀ {f : X → ℝ} {B : ℝ},
      Measurable f → (∀ y, |f y| ≤ B) →
      (∫ y, f y ∂unitDraw.map (F a x)) =
        (1-p) * (∫ y, f y ∂unitDraw.map (J a x)) + p * (∫ y, f y ∂Slice.exact π z a x)) :
    Representable π z F := by
  intro c hc
  obtain ⟨l,hl,he⟩ := hj c hc
  obtain ⟨k,d,hd,hdc,hk⟩ := success_prob hc hp hp1
  refine ⟨List.replicate k (attempt π hc hd hdc) ++ l,?_,?_⟩
  · rw [List.length_append]
    exact Nat.add_pos_right _ hl
  intro a ha ha1 x hx f B hf hb
  rw [repeat_before hz hu hc hd hdc ha ha1 k l hf hb x,hk,sub_sub_cancel,
    he a ha ha1 x hx hf hb,hmix a (hc.trans_le ha) ha1 x hx hf hb]

end ParticleReview.Shared
