module

public import Challenge
import LocalPhysicalDriftLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Completed totals as a continuous projection of three paths

The input coordinates are the historical record of the mark, its moving
strict cut and the moving unit cut. The shell average only enters under
the time integral on positive times. No continuity of this average is needed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview
variable {d : ℕ} {H : ℝ} (M : Model d) (f : Point d → ℝ)

def borelTotalIntegrand (w : LimitPaths H (Fin 3)) (s : ℝ) : ℝ :=
  r s * (pathValue w s 0 - (pathValue w s 1 - tau M (r s) f * pathValue w s 2))

private theorem abs_weighted {s x : ℝ} (hs : 0 ≤ s) : |r s * x| ≤ |x| := by
  rw [abs_mul, abs_of_pos (show 0 < r s from exp_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr hs))

private theorem abs_borelTotalIntegrand {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (w : LimitPaths H (Fin 3)) {s : ℝ} (hs : s ∈ Ioc 0 H) :
    |borelTotalIntegrand M f w s| ≤ (2+B) * ‖w‖ := by
  have hB := (abs_nonneg _).trans (hb 0)
  have h (j : Fin 3) : |pathValue w s j| ≤ ‖w‖ := by
    rw [pathValue, dite_eq_left (Ioc_subset_Icc_self hs)]
    exact (norm_le_pi_norm _ j).trans (w.norm_coe_le_norm _)
  apply (abs_weighted hs.1.le).trans
  refine (abs_sub ..).trans ((add_le_add (h 0) ((abs_sub ..).trans
    (add_le_add (h 1) (show |tau M (r s) f * pathValue w s 2| ≤ B * ‖w‖ from ?_)))).trans_eq ?_)
  · rw [abs_mul]
    exact mul_le_mul (trace_bound M hs.1 hb) (h 2) (abs_nonneg _) hB
  · ring

private theorem integrable_borelTotalIntegrand (hf : Measurable f) {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) (w : LimitPaths H (Fin 3)) :
    IntegrableOn (borelTotalIntegrand M f w) (Ioc 0 H) := by
  let U := Ioc (0:ℝ) H
  let μ := volume.comap (Subtype.val : U → ℝ)
  have : IsFiniteMeasure μ := ⟨by
    simp [μ, U, comap_subtype_coe_apply measurableSet_Ioc]
    exact measure_Ioc_lt_top⟩
  have hr : Measurable (fun s : U => r s) := Real.measurable_exp.comp measurable_subtype_coe.neg
  obtain ⟨x,hx⟩ := M.minimum_zero
  let a (s : U) : Ioo (0:ℝ) 1 := ⟨r s, exp_pos _, exp_lt_one_iff.mpr (neg_lt_zero.mpr s.2.1)⟩
  have hτ : Measurable (fun s : U => tau M (r s) f) := by
    change Measurable (fun s => tau M (a s) f)
    simp_rw [M.tau_eq_massAngularTrace hx]
    exact M.measurable_massAngularTrace hx (a := a) hr.subtype_mk (f := fun _ => f)
      (hf.comp measurable_snd)
  have hw (j : Fin 3) : Measurable (fun s : U => pathValue w s j) := by
    have hu (s : U) : (s:ℝ) ∈ Icc 0 H := Ioc_subset_Icc_self s.2
    simp only [pathValue, dite_eq_left (hu _)]
    exact ((continuous_apply j).comp (w.continuous.comp (continuous_subtype_val.subtype_mk hu))).measurable
  apply (integrableOn_iff_comap_subtypeVal measurableSet_Ioc).mpr
  exact Integrable.of_bound (hr.mul ((hw 0).sub ((hw 1).sub (hτ.mul (hw 2))))).aestronglyMeasurable
    ((2+B) * ‖w‖) (ae_of_all _ fun s => abs_borelTotalIntegrand M f hb w s.2)

theorem borelTotalMap_integrable (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (w : LimitPaths H (Fin 3)) (t : ClockInterval H) :
    IntegrableOn (fun s => r s * (pathValue w s 0 -
      (pathValue w s 1 - tau M (r s) f * pathValue w s 2))) (Ioc 0 (t:ℝ)) :=
  (integrable_borelTotalIntegrand M f hf hb w).mono_set (Ioc_subset_Ioc_right t.2.2)

theorem borelTotalMap_intervalIntegrable (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (w : LimitPaths H (Fin 3)) (t : ClockInterval H) :
    IntervalIntegrable (fun s => r s * (pathValue w s 0 -
      (pathValue w s 1 - tau M (r s) f * pathValue w s 2))) volume 0 (t:ℝ) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le t.2.1).mpr (borelTotalMap_integrable M f hf hb w t)

def borelTotalLinear (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    LimitPaths H (Fin 3) →ₗ[ℝ] C(ClockInterval H, ℝ) where
  toFun w := ⟨fun t => r t * w t 0 + ∫ s in Ioc 0 (t:ℝ), borelTotalIntegrand M f w s, by
    have hi : IntegrableOn (borelTotalIntegrand M f w) (Icc 0 H) :=
      (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr (integrable_borelTotalIntegrand M f hf hb w)
    exact ((Real.continuous_exp.comp continuous_subtype_val.neg).mul
      ((continuous_apply 0).comp w.continuous)).add
      (intervalIntegral.continuousOn_primitive hi).domRestrict⟩
  map_add' w v := by
    ext t
    have he : borelTotalIntegrand M f (w+v) =
        fun s => borelTotalIntegrand M f w s + borelTotalIntegrand M f v s := by
      funext s
      unfold borelTotalIntegrand pathValue
      split <;> simp only [ContinuousMap.add_apply, Pi.add_apply, Pi.zero_apply] <;> ring
    change r t * (w t 0 + v t 0) + (∫ s in Ioc 0 (t:ℝ), borelTotalIntegrand M f (w+v) s) =
      (r t * w t 0 + ∫ s in Ioc 0 (t:ℝ), borelTotalIntegrand M f w s) +
      (r t * v t 0 + ∫ s in Ioc 0 (t:ℝ), borelTotalIntegrand M f v s)
    have hi (u : LimitPaths H (Fin 3)) : IntegrableOn (borelTotalIntegrand M f u) (Ioc 0 (t:ℝ)) :=
      borelTotalMap_integrable M f hf hb u t
    rw [he, integral_add (hi w) (hi v)]
    ring
  map_smul' c w := by
    ext t
    have he : borelTotalIntegrand M f (c • w) = fun s => c * borelTotalIntegrand M f w s := by
      funext s
      unfold borelTotalIntegrand pathValue
      split <;> simp only [ContinuousMap.smul_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] <;> ring
    change r t * (c * w t 0) + (∫ s in Ioc 0 (t:ℝ), borelTotalIntegrand M f (c • w) s) =
      c * (r t * w t 0 + ∫ s in Ioc 0 (t:ℝ), borelTotalIntegrand M f w s)
    rw [he, integral_const_mul]
    ring

/-- Uniformly continuous linear projection for a bounded Borel mark. -/
def borelTotalMap (hH : 0 ≤ H) (f : Point d → ℝ) (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    LimitPaths H (Fin 3) →L[ℝ] C(ClockInterval H, ℝ) :=
  (borelTotalLinear M f hf hb).mkContinuous (1 + (2+B)*H) fun w => by
    have hB := (abs_nonneg _).trans (hb 0)
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 (t:ℝ))
      (f := borelTotalIntegrand M f w) (C := (2+B) * ‖w‖) measure_Ioc_lt_top
      (fun _ hs => abs_borelTotalIntegrand M f hb w (Ioc_subset_Ioc_right t.2.2 hs))
    rw [Real.volume_real_Ioc, sub_zero, max_eq_left t.2.1] at h
    change |r t * w t 0 + ∫ s in Ioc 0 (t:ℝ), borelTotalIntegrand M f w s| ≤ _
    exact (abs_add_le ..).trans ((add_le_add ((abs_weighted t.2.1).trans
      ((norm_le_pi_norm _ 0).trans (w.norm_coe_le_norm t)))
      (h.trans (mul_le_mul_of_nonneg_left t.2.2 (by positivity)))).trans_eq (by ring))

theorem borelTotalMap_apply (hH : 0 ≤ H) (f : Point d → ℝ) (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (w : LimitPaths H (Fin 3)) (t : ClockInterval H) :
    borelTotalMap M hH f hf hb w t = r t * w t 0 +
      ∫ s in Ioc 0 (t:ℝ), r s * (pathValue w s 0 -
        (pathValue w s 1 - tau M (r s) f * pathValue w s 2)) := rfl

end ParticleReview
