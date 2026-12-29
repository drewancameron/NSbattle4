module

public import ParticleModerateRate

/-! # Exponentially rare rows in a moderate exponential tilt

A bounded sum has tilt of order o(N), so an exp(-cN) exception
is negligible under the tilt at every required exponential rate.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real NestedSampling
namespace ParticleReview.Moderate

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {h : ℕ → ℝ} {U Z : ∀ n, Ω n → ℝ}

def SublinearExp (U : ∀ n, Ω n → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ∀ ω, U n ω ≤ exp (c*population n)

omit [∀ n, MeasurableSpace (Ω n)] in
theorem small_exp_sum (hh : Scale h) {X A : ∀ n, Ω n → ℝ}
    {C : ℝ} (bx : ∀ n ω, |X n ω| ≤ sqrt (population n)*C)
    (ba : ∀ n ω, |A n ω| ≤ C) (θ : ℝ) :
    SublinearExp (fun n ω => exp (θ*h n*X n ω - θ^2/2*h n^2*A n ω)) := by
  intro c hc
  have ht : Tendsto (fun n => |θ| * (h n / sqrt (population n))*C +
      θ^2/2*(h n / sqrt (population n))^2*C) atTop (𝓝 0) := by
    simpa using ((hh.small.const_mul |θ|).mul_const C).add
      (((hh.small.pow 2).const_mul (θ^2/2)).mul_const C)
  filter_upwards [ht.eventually (ge_mem_nhds hc),hh.pos] with n hn hp ω
  let N := population n
  have hN : 0 < N := by unfold N population; positivity
  have hs := Real.sqrt_pos.mpr hN
  apply exp_le_exp.mpr
  apply (le_abs_self _).trans ((abs_sub ..).trans _)
  rw [abs_mul,abs_mul,abs_of_pos hp,abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ θ^2/2*h n^2)]
  apply (add_le_add (mul_le_mul_of_nonneg_left (bx n ω) (by positivity))
    (mul_le_mul_of_nonneg_left (ba n ω) (by positivity))).trans
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hn hN.le)
  change |θ| * h n * (sqrt N*C) + θ^2/2*h n^2*C =
    (|θ| * (h n / sqrt N)*C + θ^2/2*(h n / sqrt N)^2*C)*N
  field_simp
  rw [Real.sq_sqrt hN.le]
  ring

theorem compare_exp (hh : Scale h) (hu : SublinearExp U) (hz : ∀ n ω, 0 ≤ Z n ω)
    (iu : ∀ᶠ n in atTop, Integrable (U n) (μ n)) (iz : ∀ᶠ n in atTop, Integrable (Z n) (μ n))
    {a c : ℝ} (hc : 0 < c) (he : ∀ᶠ n in atTop,
      (μ n).real {ω | exp (a*h n^2)*Z n ω < U n ω} ≤ exp (-c*population n)) (r : ℝ) :
    ∀ᶠ n in atTop, (∫ ω, U n ω ∂μ n) ≤
      exp (a*h n^2)*(∫ ω, Z n ω ∂μ n) + exp (r*h n^2) := by
  have ht : Tendsto (fun n => -r*(h n / sqrt (population n))^2) atTop (𝓝 0) := by
    simpa using (hh.small.pow 2).const_mul (-r)
  filter_upwards [he,hu _ (half_pos hc),iu,iz,ht.eventually (ge_mem_nhds (half_pos hc))]
    with n hn hb hi hj hr
  let E := {ω | exp (a*h n^2)*Z n ω < U n ω}
  let F := toMeasurable (μ n) E
  have hm : MeasurableSet F := measurableSet_toMeasurable ..
  have hf : (μ n).real F ≤ exp (-c*population n) := by
    simpa only [F,Measure.real,measure_toMeasurable] using hn
  let b := exp (c/2*population n)
  have hp (ω) : U n ω ≤ exp (a*h n^2) * Z n ω + F.indicator (fun _ => b) ω := by
    by_cases hw : ω ∈ F
    · rw [indicator_of_mem hw]
      exact (hb ω).trans (le_add_of_nonneg_left (mul_nonneg (exp_pos _).le (hz n ω)))
    · rw [indicator_of_notMem hw,add_zero]
      exact le_of_not_gt (fun h => hw (subset_toMeasurable (μ n) E h))
  have ii := (integrable_const (μ := μ n) b).indicator hm
  refine (integral_mono hi ((hj.const_mul _).add ii) hp).trans ?_
  change (∫ ω, exp (a*h n^2)*Z n ω + F.indicator (fun _ => b) ω ∂μ n) ≤ _
  rw [integral_add (hj.const_mul _) ii,integral_const_mul,integral_indicator_const _ hm,smul_eq_mul]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right hf (exp_pos _).le).trans ?_)
  rw [← exp_add, exp_le_exp]
  have hN : 0 < population n := by unfold population; positivity
  rw [div_pow,Real.sq_sqrt hN.le,← mul_div_assoc] at hr
  linarith [(div_le_iff₀ hN).mp hr]

end ParticleReview.Moderate
