module

public import Challenge
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The continuous evidence projection in G5.55 -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped Topology Interval
namespace NestedSampling
variable {H : ℝ}

/-- Weighted difference of the two paths, using their endpoint values outside the horizon. -/
def evidencePathIntegrand (hH : 0 ≤ H)
    (p : C(ClockInterval H, ℝ) × C(ClockInterval H, ℝ)) (s : ℝ) : ℝ :=
  r s * (p.1 (projIcc 0 H hH s) - p.2 (projIcc 0 H hH s))

theorem continuous_evidencePathIntegrand (hH : 0 ≤ H)
    (p : C(ClockInterval H, ℝ) × C(ClockInterval H, ℝ)) :
    Continuous (evidencePathIntegrand hH p) :=
  (Real.continuous_exp.comp continuous_id.neg).mul
    ((p.1.continuous.comp continuous_projIcc).sub (p.2.continuous.comp continuous_projIcc))

/-- Algebraic form of the evidence projection before equipping it with the uniform norm. -/
def evidenceLinearMap (hH : 0 ≤ H) :
    (C(ClockInterval H, ℝ) × C(ClockInterval H, ℝ)) →ₗ[ℝ] C(ClockInterval H, ℝ) where
  toFun p := ⟨fun t => r t * p.1 t + ∫ s in 0..(t:ℝ), evidencePathIntegrand hH p s,
    ((Real.continuous_exp.comp continuous_subtype_val.neg).mul p.1.continuous).add
      ((intervalIntegral.continuous_primitive (fun _ _ =>
        (continuous_evidencePathIntegrand hH p).intervalIntegrable _ _) 0).comp continuous_subtype_val)⟩
  map_add' p q := by
    ext t
    have he : evidencePathIntegrand hH (p+q) = fun s => evidencePathIntegrand hH p s + evidencePathIntegrand hH q s := by
      funext s
      simp only [evidencePathIntegrand,Prod.fst_add,Prod.snd_add,ContinuousMap.add_apply]
      ring
    change r t * (p.1 t + q.1 t) + (∫ s in 0..(t:ℝ), evidencePathIntegrand hH (p+q) s) =
      (r t * p.1 t + ∫ s in 0..(t:ℝ), evidencePathIntegrand hH p s) +
      (r t * q.1 t + ∫ s in 0..(t:ℝ), evidencePathIntegrand hH q s)
    rw [he,intervalIntegral.integral_add (continuous_evidencePathIntegrand hH p |>.intervalIntegrable _ _)
      (continuous_evidencePathIntegrand hH q |>.intervalIntegrable _ _)]
    ring
  map_smul' a p := by
    ext t
    have he : evidencePathIntegrand hH (a • p) = fun s => a * evidencePathIntegrand hH p s := by
      funext s
      change r s * (a * p.1 _ - a * p.2 _) = a * (r s * (p.1 _ - p.2 _))
      ring
    change r t * (a * p.1 t) + (∫ s in 0..(t:ℝ), evidencePathIntegrand hH (a • p) s) =
      a * (r t * p.1 t + ∫ s in 0..(t:ℝ), evidencePathIntegrand hH p s)
    rw [he,intervalIntegral.integral_const_mul]
    ring

private theorem abs_weight_mul_le {s x : ℝ} (hs : 0 ≤ s) : |r s * x| ≤ |x| := by
  rw [abs_mul,abs_of_pos (show 0 < r s from exp_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr hs))

private theorem abs_evidenceLinearMap_le (hH : 0 ≤ H)
    (p : C(ClockInterval H, ℝ) × C(ClockInterval H, ℝ)) (t : ClockInterval H) :
    |evidenceLinearMap hH p t| ≤ (1+H)*‖p.1‖ + H*‖p.2‖ := by
  have hp := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t:ℝ))
    (f := evidencePathIntegrand hH p) (C := ‖p.1‖+‖p.2‖) fun s hs => by
      rw [uIoc_of_le t.2.1] at hs
      exact (abs_weight_mul_le hs.1.le).trans ((abs_sub ..).trans
        (add_le_add (p.1.norm_coe_le_norm _) (p.2.norm_coe_le_norm _)))
  rw [sub_zero,abs_of_nonneg t.2.1] at hp
  apply (abs_add_le ..).trans ((add_le_add ((abs_weight_mul_le t.2.1).trans (p.1.norm_coe_le_norm t))
    (hp.trans (mul_le_mul_of_nonneg_left t.2.2 (by positivity)))).trans_eq ?_)
  ring

/-- The total evidence projection of G5.55 on the interpolated historical
likelihood record and the centered live likelihood path. -/
def evidenceProjectionPath (hH : 0 ≤ H) :
    (C(ClockInterval H, ℝ) × C(ClockInterval H, ℝ)) →L[ℝ] C(ClockInterval H, ℝ) :=
  (evidenceLinearMap hH).mkContinuous (1+2*H) fun p => by
    apply (ContinuousMap.norm_le _ (mul_nonneg (by positivity) (norm_nonneg _))).mpr
    intro t
    apply (abs_evidenceLinearMap_le hH p t).trans
    exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left ‖p.1‖ ‖p.2‖) (by positivity : 0 ≤ 1+H))
      (mul_le_mul_of_nonneg_left (le_max_right ‖p.1‖ ‖p.2‖) hH)).trans_eq (by rw [Prod.norm_def]; ring)

/-- Formula with the oriented interval integral, as in the physical row comparison. -/
theorem evidenceProjectionPath_apply (hH : 0 ≤ H)
    (p : C(ClockInterval H, ℝ) × C(ClockInterval H, ℝ)) (t : ClockInterval H) :
    evidenceProjectionPath hH p t = r t * p.1 t +
      ∫ s in 0..(t:ℝ), r s * (p.1 (projIcc 0 H hH s) - p.2 (projIcc 0 H hH s)) := rfl

/-- Evaluation in the challenge's open-interval convention. Any extensions
of the two continuous inputs give the same projected value on the horizon. -/
theorem evidenceProjectionPath_eq_Ioo (hH : 0 ≤ H)
    (p : C(ClockInterval H, ℝ) × C(ClockInterval H, ℝ)) (x v : ℝ → ℝ)
    (hx : ∀ s : ClockInterval H, x s = p.1 s) (hv : ∀ s : ClockInterval H, v s = p.2 s)
    (t : ClockInterval H) : evidenceProjectionPath hH p t =
      r t * x t + ∫ s in Ioo 0 (t:ℝ), r s * (x s - v s) := by
  rw [evidenceProjectionPath_apply, hx t,intervalIntegral.integral_of_le t.2.1,
    integral_Ioc_eq_integral_Ioo]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  let u : ClockInterval H := ⟨s,hs.1.le,hs.2.le.trans t.2.2⟩
  have hproj : projIcc 0 H hH s = u := projIcc_of_mem hH u.2
  change r s * (p.1 (projIcc 0 H hH s) - p.2 (projIcc 0 H hH s)) = r s * (x u - v u)
  rw [hproj,hx u,hv u]

theorem evidenceProjectionPath_zero (hH : 0 ≤ H)
    (p : C(ClockInterval H, ℝ) × C(ClockInterval H, ℝ)) :
    evidenceProjectionPath hH p ⟨0,le_rfl,hH⟩ = p.1 ⟨0,le_rfl,hH⟩ := by
  simp [evidenceProjectionPath_apply,r]

/-- The two coordinates have separate stability constants in the uniform norm. -/
theorem evidenceProjectionPath_dist_le (hH : 0 ≤ H)
    (p q : C(ClockInterval H, ℝ) × C(ClockInterval H, ℝ)) :
    dist (evidenceProjectionPath hH p) (evidenceProjectionPath hH q) ≤
      (1+H)*dist p.1 q.1 + H*dist p.2 q.2 := by
  apply (ContinuousMap.dist_le (add_nonneg (mul_nonneg (by positivity) dist_nonneg)
    (mul_nonneg hH dist_nonneg))).mpr
  intro t
  have h := abs_evidenceLinearMap_le hH (p-q) t
  change |evidenceProjectionPath hH (p-q) t| ≤ _ at h
  simpa only [map_sub,ContinuousMap.sub_apply,Real.dist_eq,Prod.fst_sub,Prod.snd_sub,dist_eq_norm,Real.norm_eq_abs] using h

theorem measurable_evidenceProjectionPath (hH : 0 ≤ H) : Measurable (evidenceProjectionPath hH) :=
  (evidenceProjectionPath hH).continuous.measurable

/-- Pathwise G5.55 stability also compares integrable raw observations with
a continuous input pair. A single pair of coordinate error bounds works
at every time of the closed horizon, including the last partial cell. -/
theorem abs_sub_evidenceProjectionPath_le (hH : 0 ≤ H)
    (p : C(ClockInterval H, ℝ) × C(ClockInterval H, ℝ)) (x v : ℝ → ℝ)
    {dx dv : ℝ} (hx : ∀ t : ClockInterval H, |x t - p.1 t| ≤ dx)
    (hv : ∀ t : ClockInterval H, |v t - p.2 t| ≤ dv) (t : ClockInterval H)
    (hi : IntervalIntegrable (fun s => r s * (x s - v s)) volume 0 (t:ℝ)) :
    |(r t * x t + ∫ s in 0..(t:ℝ), r s * (x s - v s)) - evidenceProjectionPath hH p t| ≤
      (1+H)*dx + H*dv := by
  let g := evidencePathIntegrand hH p
  have hg := (continuous_evidencePathIntegrand hH p).intervalIntegrable (μ := volume) 0 (t:ℝ)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t:ℝ))
    (f := fun s => r s * (x s-v s) - g s) (C := dx+dv) fun s hs => by
      rw [uIoc_of_le t.2.1] at hs
      let u : ClockInterval H := ⟨s,hs.1.le,hs.2.trans t.2.2⟩
      have he : g s = r s * (p.1 u - p.2 u) := by
        simp only [g,evidencePathIntegrand,projIcc_of_mem hH u.2,u]
      rw [he, ← mul_sub, sub_sub_sub_comm]
      exact (abs_weight_mul_le hs.1.le).trans ((abs_sub ..).trans (add_le_add (hx u) (hv u)))
  rw [sub_zero,abs_of_nonneg t.2.1] at hb
  have h₀ : 0 ≤ dx+dv := add_nonneg ((abs_nonneg _).trans (hx t)) ((abs_nonneg _).trans (hv t))
  change |(r t * x t + ∫ s in 0..(t:ℝ), r s * (x s-v s)) -
      (r t * p.1 t + ∫ s in 0..(t:ℝ), g s)| ≤ _
  rw [add_sub_add_comm,← mul_sub,← intervalIntegral.integral_sub hi hg]
  exact (abs_add_le ..).trans ((add_le_add ((abs_weight_mul_le t.2.1).trans (hx t))
    (hb.trans (mul_le_mul_of_nonneg_left t.2.2 h₀))).trans_eq (by ring))

end NestedSampling
