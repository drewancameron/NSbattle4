module

public import RecordComparisonBounds
public import BackwardNoiseEquation
public import ComparisonSimplex

/-! # Evaluation of the nonlinear comparison on fixed-depth simplexes -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d : ℕ}

/-- Evaluate a physical row field on the earliest time and the entire ordered word.
Depth zero is the original terminal pair. -/
def orderedRecordCoordinate (M : Model d) {n k : ℕ}
    (X : Noise M.toSamplerData n → ℝ → (Point d → ℝ) → ℝ)
    (t : ℝ) (f : Point d → ℝ) (u : Fin k → ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  X ω (comparisonTime t u) (orderedResponse M u f)

/-- Joint measurability and a pointwise envelope on the physical simplex.
The envelope here is allowed to depend on both the row and the depth. -/
def BoundedSimplexFamily {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (t : ℝ) (F : (Fin k → ℝ) → Ω → ℝ) : Prop :=
  Measurable (fun p : (timeSimplex k 0 t) × Ω => F p.1.val p.2) ∧
    ∃ B : ℝ, ∀ u ∈ timeSimplex k 0 t, ∀ ω, |F u ω| ≤ B

theorem integrableOn_of_measurable_simplex_family {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} {t : ℝ} {F : (Fin k → ℝ) → Ω → ℝ} (hF : BoundedSimplexFamily t F) (ω : Ω) :
    IntegrableOn (fun u => F u ω) (timeSimplex k 0 t) := by
  obtain ⟨hm,B,hb⟩ := hF
  have hS := measurableSet_timeSimplex k 0 t
  refine IntegrableOn.of_bound (timeSimplex_volume_lt_top _ _ _) ?_ B ?_
  · exact (aemeasurable_restrict_of_measurable_subtype (f := fun u => F u ω) hS
      (hm.comp (measurable_id.prodMk (measurable_const (a := ω))))).aestronglyMeasurable
  · exact (ae_restrict_mem hS).mono (fun u hu => hb u hu ω)

theorem ordered_recordComparisonError_regular (M : Model d) (n k : ℕ) {H t : ℝ}
    (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    BoundedSimplexFamily t (orderedRecordCoordinate (k := k) M (recordComparisonError M n) t f) := by
  let U : Set (Fin k → ℝ) := timeSimplex k 0 t
  let F (u : U) := orderedResponse M u.val f
  have hB (u : U) : ∀ x, |F u x| ≤ 2^k * C :=
    abs_orderedResponse_le_of_surface_unit M (surface_unit_of_model M) le_rfl u.2 hb
  obtain ⟨m,hm⟩ := M.minimum_zero
  have hF : Measurable (Function.uncurry F) := measurable_orderedResponse_of_angular M hm
    (fun a g _ _ => M.tau_eq_massAngularTrace hm a g) (u := fun u : U => u.val)
    (fun i => (measurable_pi_apply i).comp measurable_subtype_coe) (fun u i => (u.2.2 i).1) hf hb
  have hq : Measurable (fun u : U => comparisonTime t u.val) := (measurable_comparisonTime k t).comp measurable_subtype_coe
  have htest : Measurable (fun p : (↥U × Noise M.toSamplerData n) × Point d => F p.1.1 p.2) :=
    hF.comp (measurable_fst.fst.prodMk measurable_snd)
  constructor
  · exact (measurable_centeredRecord_param (A := ↥U × Noise M.toSamplerData n) M n (ω := Prod.snd) measurable_snd (hq.comp measurable_fst)
      (f := fun p => F p.1) htest).sub (measurable_backwardNoise_param (A := ↥U × Noise M.toSamplerData n) M n (ω := Prod.snd) measurable_snd
      (hq.comp measurable_fst) (f := fun p => F p.1) htest (fun p => hB p.1))
  · refine ⟨2*Real.sqrt (population n)*(1+H)*(2^k*C) +
      2*Real.sqrt (population n)*(1+H)*(2^k*C*Real.exp (2*H)), ?_⟩
    intro u hu ω
    have hv := comparisonTime_mem ht hu
    have hmF : Measurable (F ⟨u,hu⟩) := hF.of_uncurry_left
    apply (abs_sub _ _).trans (add_le_add _ (abs_backwardNoise_le M n ω hv (hB ⟨u,hu⟩)))
    apply (abs_centeredRecord_le M n ω hv.1 hmF (hB ⟨u,hu⟩)).trans
    have hC := (abs_nonneg _).trans (hb 0)
    gcongr
    exact hv.2

theorem ordered_recordComparisonResidual_regular (M : Model d) (n k : ℕ) {H t : ℝ}
    (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    BoundedSimplexFamily t (orderedRecordCoordinate (k := k) M (recordComparisonResidual M n) t f) := by
  classical
  let Ω := Noise M.toSamplerData n
  let U : Set (Fin k → ℝ) := timeSimplex k 0 t
  let V : Set (Fin (k+1) → ℝ) := timeSimplex (k+1) 0 t
  let q (u : U) := comparisonTime t u.val
  let E {j : ℕ} := orderedRecordCoordinate (k := j) M (recordComparisonError M n) t f
  obtain ⟨hE,B,hB⟩ := ordered_recordComparisonError_regular M n k ht hf hb
  obtain ⟨hE',B',hB'⟩ := ordered_recordComparisonError_regular M n (k+1) ht hf hb
  let A := ↥U × Ω
  let S := {p : A × ℝ | p.2 ∈ Ioo 0 (q p.1.1)}
  have hq : Measurable q := (measurable_comparisonTime k t).comp measurable_subtype_coe
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (hq.comp measurable_fst.fst))
  let G (p : A × ℝ) := if p ∈ S then E (Fin.cons p.2 p.1.1.val) p.1.2 else 0
  have hcons : Measurable (fun p : S => (Fin.cons p.val.2 p.val.1.1.val : Fin (k+1) → ℝ)) := by
    apply Measurable.of_eval
    intro i
    cases i using Fin.cases with
    | zero => exact measurable_subtype_coe.snd
    | succ i => exact (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_subtype_coe.fst.fst)
  have hV (p : S) : Fin.cons p.val.2 p.val.1.1.val ∈ V :=
    (mem_timeSimplex_cons_iff ..).mpr ⟨p.val.1.1.property,p.property⟩
  have hG : Measurable G :=
    (hE'.comp ((show Measurable (fun p : S => (⟨_,hV p⟩ : V)) from hcons.subtype_mk).prodMk
      measurable_subtype_coe.fst.snd)).dite measurable_const hS
  have he (p : A) : recordComparisonResidual M n p.2 (q p.1) (orderedResponse M p.1.val f) =
      E p.1.val p.2 - ∫ v, G (p,v) := by
    have hv := comparisonTime_mem ht p.1.property
    have hF := measurable_orderedResponse_of_angular (A := U) M (Classical.choose_spec M.minimum_zero)
      (fun a g _ _ => M.tau_eq_massAngularTrace (Classical.choose_spec M.minimum_zero) a g)
      (u := fun u : U => u.val) (fun i => (measurable_pi_apply i).comp measurable_subtype_coe)
      (fun u i => (u.2.2 i).1) hf hb
    have h := centeredRecord_sub_backwardNoise_eq_residual_add_integral M n p.2 hv.1
      (f := orderedResponse M p.1.val f) (hF.comp ((measurable_const (a := p.1)).prodMk measurable_id))
      (abs_orderedResponse_le_of_surface_unit M (surface_unit_of_model M) le_rfl p.1.property hb)
    rw [intervalIntegral.integral_of_le hv.1, integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo] at h
    have heq (v : ℝ) : G (p,v) = (Ioo 0 (q p.1)).indicator
        (fun v => recordComparisonError M n p.2 v (backwardGenerator M v (orderedResponse M p.1.val f))) v := by
      simp [G,S,Set.indicator,E,orderedRecordCoordinate,comparisonTime,orderedResponse_cons,Fin.cons_zero]
    simp_rw [heq]
    exact eq_sub_of_add_eq h.symm
  constructor
  · change Measurable fun p : A => recordComparisonResidual M n p.2 (q p.1) (orderedResponse M p.1.val f)
    simp_rw [he]
    exact hE.sub (hG.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  · refine ⟨B + |B'| * H, ?_⟩
    intro u hu ω
    let p : A := (⟨u,hu⟩,ω)
    change |recordComparisonResidual M n p.2 (q p.1) (orderedResponse M p.1.val f)| ≤ _
    rw [he p]
    refine (abs_sub _ _).trans (add_le_add (hB u hu ω) ?_)
    have hi : (∫ v, G (p,v)) = ∫ v in Ioo 0 (q p.1), E (Fin.cons v u) ω := by
      rw [← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae (ae_of_all _ _)
      intro v
      simp [G,S,p,Set.indicator]
    rw [hi]
    change ‖∫ v in Ioo 0 (comparisonTime t u), E (Fin.cons v u) ω‖ ≤ _
    apply (norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo 0 (comparisonTime t u))
      (f := fun v => E (Fin.cons v u) ω) (C := |B'|) measure_Ioo_lt_top (fun v hv =>
      (hB' _ ((mem_timeSimplex_cons_iff ..).mpr ⟨hu,hv⟩) ω).trans (le_abs_self B'))).trans
    rw [Real.volume_real_Ioo, sub_zero, max_eq_left (comparisonTime_mem ht hu).1]
    exact mul_le_mul_of_nonneg_left (comparisonTime_mem ht hu).2 (abs_nonneg _)

end NestedSampling
