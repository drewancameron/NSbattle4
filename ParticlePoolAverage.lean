module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Uniform choice among eligible indices of a finite conditional pool -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace ParticleReview.Pool

variable {X : Type} {m : ℕ} {z f : X → ℝ} {a : ℝ}

/-- The seed always gets one vote, even at the boundary. Repeated values
in the pool contribute once for each passing index. -/
def avg (z : X → ℝ) (a : ℝ) (f : X → ℝ) (x : X) (y : Fin m → X) : ℝ :=
  (f x + ∑ i, if z (y i) < a then f (y i) else 0) /
    (1 + ∑ i, if z (y i) < a then (1 : ℝ) else 0)

/-- Expectation over independent candidates with common conditional law μ. -/
def op [MeasurableSpace X] (μ : Measure X) (m : ℕ) (z : X → ℝ) (a : ℝ)
    (f : X → ℝ) (x : X) : ℝ :=
  ∫ y : Fin m → X, avg z a f x y ∂Measure.pi (fun _ => μ)

theorem measurable_avg [MeasurableSpace X] (m : ℕ) (hz : Measurable z)
    (hf : Measurable f) :
    Measurable (fun t : (ℝ × X) × (Fin m → X) => avg z t.1.1 f t.1.2 t.2) := by
  unfold avg
  have h (i : Fin m) : MeasurableSet {t : (ℝ × X) × (Fin m → X) | z (t.2 i) < t.1.1} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  refine Measurable.div (Measurable.add (by fun_prop) (Finset.measurable_fun_sum _ fun i _ =>
    Measurable.ite (h i) (by fun_prop) measurable_const)) ?_
  exact measurable_const.add (Finset.measurable_fun_sum _ fun i _ =>
    Measurable.ite (h i) measurable_const measurable_const)

variable {B : ℝ}

theorem denom_pos (z : X → ℝ) (a : ℝ) (y : Fin m → X) :
    0 < 1 + ∑ i, if z (y i) < a then (1 : ℝ) else 0 :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ =>
    ite_nonneg zero_le_one le_rfl)

theorem abs_avg_le (z : X → ℝ) (a : ℝ) (hb : ∀ x, |f x| ≤ B) (x : X) (y : Fin m → X) :
    |avg z a f x y| ≤ B := by
  unfold avg
  rw [abs_div, abs_of_pos (denom_pos z a y), div_le_iff₀ (denom_pos z a y), mul_add,
    mul_one, Finset.mul_sum]
  refine (abs_add_le _ _).trans (add_le_add (hb x)
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)))
  by_cases h : z (y i) < a <;> simp [h, hb]

variable [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (m : ℕ)

theorem integrable_avg (hz : Measurable z) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ B) (a : ℝ) (x : X) :
    Integrable (avg z a f x) (Measure.pi fun _ : Fin m => μ) := by
  have hm : Measurable (avg (m := m) z a f x) :=
    (measurable_avg m hz hf).comp (measurable_const (a := (a,x)) |>.prodMk measurable_id)
  exact Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs]
    exact abs_avg_le z a hb x y)

theorem measurable_op (hz : Measurable z) (hf : Measurable f) :
    Measurable (fun t : ℝ × X => op μ m z t.1 f t.2) :=
  (measurable_avg m hz hf).stronglyMeasurable.integral_prod_right.measurable

theorem abs_op_le (z : X → ℝ) (a : ℝ) (hb : ∀ x, |f x| ≤ B) (x : X) :
    |op μ m z a f x| ≤ B := by
  unfold op
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := B) (ae_of_all _ fun y => ?_)).trans_eq
    (by simp)
  rw [Real.norm_eq_abs]
  exact abs_avg_le z a hb x y

end ParticleReview.Pool
