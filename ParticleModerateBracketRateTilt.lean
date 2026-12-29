module

public import ParticleModerateRate

/-! # Elementary comparisons of exponential tilts on one probability space -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace ParticleReview.Moderate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {h x θ δ s : ℝ}

theorem tilt_tail (hh : 0 < h) (ht : 0 < θ) (x : ℝ)
    (ha : Integrable (fun ω => exp (θ*h*X ω)) μ)
    (hb : Integrable (fun ω => exp (-θ*h*X ω)) μ) :
    exp (θ*x*h^2)*μ.real {ω | x*h ≤ |X ω|} ≤
      (∫ ω, exp (θ*h*X ω) ∂μ) + (∫ ω, exp (-θ*h*X ω) ∂μ) := by
  let Z := fun ω => exp (θ*h*X ω)+exp (-θ*h*X ω)
  have hp (ω) : 0 ≤ Z ω := by unfold Z; positivity
  rw [← integral_add ha hb]
  apply le_trans _ (mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hp)
    (ha.add hb) (exp (θ*x*h^2)))
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (exp_nonneg _)
  intro ω hω
  have he := mul_le_mul_of_nonneg_left (show x*h ≤ |X ω| from hω) (mul_pos ht hh).le
  change exp (θ*x*h^2) ≤ Z ω
  rcases le_total 0 (X ω) with hp' | hp'
  · rw [abs_of_nonneg hp'] at he
    exact (exp_le_exp.mpr (by linarith only [he] : θ*x*h^2 ≤ θ*h*X ω)).trans
      (le_add_of_nonneg_right (exp_nonneg _))
  · rw [abs_of_nonpos hp'] at he
    exact (exp_le_exp.mpr (by linarith only [he] : θ*x*h^2 ≤ -θ*h*X ω)).trans
      (le_add_of_nonneg_left (exp_nonneg _))

private theorem tilt_inside (θ : ℝ) (hh : 0 < h) {y : ℝ} (hy : |y-x*h| < δ*h) :
    exp (θ*h*y) ≤ exp ((θ*x+|θ| * δ)*h^2) := by
  have hl := (le_abs_self (θ*h*(y-x*h)))
  rw [abs_mul,abs_mul,abs_of_pos hh] at hl
  apply exp_le_exp.mpr
  linarith only [hl,mul_le_mul_of_nonneg_left hy.le (by positivity : 0 ≤ |θ| * h)]

private theorem tilt_outside (θ : ℝ) (hh : 0 < h) (hs : 0 < s)
    {y : ℝ} (hy : δ*h ≤ |y-x*h|) :
    exp (θ*h*y) ≤
      exp (-s*(x+δ)*h^2)*exp ((θ+s)*h*y) + exp (s*(x-δ)*h^2)*exp ((θ-s)*h*y) := by
  rw [← exp_add,← exp_add]
  have he := mul_le_mul_of_nonneg_left hy (mul_pos hs hh).le
  rcases le_total 0 (y-x*h) with hp | hp
  · rw [abs_of_nonneg hp] at he
    exact (exp_le_exp.mpr (by linarith only [he] :
      θ*h*y ≤ -s*(x+δ)*h^2+(θ+s)*h*y)).trans (le_add_of_nonneg_right (exp_nonneg _))
  · rw [abs_of_nonpos hp] at he
    exact (exp_le_exp.mpr (by linarith only [he] :
      θ*h*y ≤ s*(x-δ)*h^2+(θ-s)*h*y)).trans (le_add_of_nonneg_left (exp_nonneg _))

/-- Compare the tilted integral to the mass near x and the two integrals
at displaced tilts. This bound is valid for any positive displacement. -/
theorem tilt_interval (hh : 0 < h) (hs : 0 < s) (x δ : ℝ) (hx : Measurable X)
    (hi : Integrable (fun ω => exp (θ*h*X ω)) μ)
    (ha : Integrable (fun ω => exp ((θ+s)*h*X ω)) μ)
    (hb : Integrable (fun ω => exp ((θ-s)*h*X ω)) μ) :
    (∫ ω, exp (θ*h*X ω) ∂μ) ≤
      μ.real {ω | |X ω-x*h| < δ*h} * exp ((θ*x+|θ| * δ)*h^2) +
      (exp (-s*(x+δ)*h^2)*(∫ ω, exp ((θ+s)*h*X ω) ∂μ) +
        exp (s*(x-δ)*h^2)*(∫ ω, exp ((θ-s)*h*X ω) ∂μ)) := by
  let E := {ω | |X ω-x*h| < δ*h}
  let B := exp ((θ*x+|θ| * δ)*h^2)
  let A := exp (-s*(x+δ)*h^2)
  let C := exp (s*(x-δ)*h^2)
  have hm : MeasurableSet E := measurableSet_lt (continuous_abs.measurable.comp (hx.sub_const _)) measurable_const
  have hI := (integrable_const (μ := μ) B).indicator hm
  have ja : Integrable (fun ω => A*exp ((θ+s)*h*X ω) + C*exp ((θ-s)*h*X ω)) μ :=
    (ha.const_mul A).add (hb.const_mul C)
  apply le_trans _ (le_of_eq (show
    (∫ ω, E.indicator (fun _ => B) ω + (A*exp ((θ+s)*h*X ω) + C*exp ((θ-s)*h*X ω)) ∂μ) =
      _ by
      rw [integral_add hI ja,integral_indicator_const _ hm,
        smul_eq_mul,integral_add (ha.const_mul A) (hb.const_mul C),integral_const_mul,
        integral_const_mul]))
  apply integral_mono hi (hI.add ((ha.const_mul A).add (hb.const_mul C)))
  intro ω
  change exp (θ*h*X ω) ≤ E.indicator (fun _ => B) ω + (A*_ + C*_)
  by_cases hw : ω ∈ E
  · rw [indicator_of_mem hw]
    exact (tilt_inside θ hh (show |X ω-x*h| < δ*h from hw)).trans
      (le_add_of_nonneg_right (by unfold A C; positivity))
  · rw [indicator_of_notMem hw,zero_add]
    exact tilt_outside θ hh hs (le_of_not_gt hw)

end ParticleReview.Moderate
