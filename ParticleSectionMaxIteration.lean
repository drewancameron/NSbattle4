module

public import ParticleSectionMaxExponential

/-! # Historical exponential moments on the direct section row -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Real
namespace ParticleReview.Growing
open Pool Menu

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    (ρ : Measure X) [IsProbabilityMeasure ρ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {p q B s : ℝ}

/-- Exponential moment for any bounded nonnegative test with small enough
backward sup norm. The initial Lᵖ budget s need not control the sup norm. -/
theorem recordExp_lp (h : (ρ ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hp : p.HolderConjugate q) (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hl : BirthBound μ D Q z F) (n k : ℕ)
    (hf : Measurable f) (h0 : 0 ≤ f) (hb : ∀ x, |f x| ≤ B)
    (hB : (1+2/(n+1:ℝ))^k * B ≤ 1)
    (hs : 0 ≤ s) (hi : (∫ x, f x^p ∂ρ) ≤ s^p) :
    (∫ ζ, exp (recordSum z f (Slice.past z F k ζ)) ∂directLaw ρ μ n) ≤
      exp (2 * population n * ((1+2/(n+1:ℝ)*q)^k*s)) := by
  have hq := hp.symm.pos
  induction k generalizing f B s with
  | zero =>
    rw [pow_zero,one_mul] at hB ⊢
    exact recordExp_zero ρ μ z F n hf h0 (fun x => (hb x).trans hB)
      ((Real.rpow_le_rpow_iff (integral_nonneg h0) hs hp.pos).mp
        ((bounded_rpow_jensen ρ hp.lt.le hf h0 hb).trans hi))
  | succ k ih =>
    let r := 2/(n+1:ℝ)
    have hr : 0 ≤ r := by unfold r; positivity
    let M := maxStep D Q z f
    let u (x : X) := f x + r*M x
    have hu : Measurable u := hf.add (measurable_const.mul (measurable_maxStep D Q hz hf))
    have hn : 0 ≤ u := fun x => add_nonneg (h0 x)
      (mul_nonneg hr (maxStep_nonneg D Q z h0 x))
    have hb' (x) : |u x| ≤ (1+r)*B := by
      rw [abs_of_nonneg (hn x),add_mul,one_mul]
      exact add_le_add ((le_abs_self _).trans (hb x)) (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (maxStep_bound D Q hz h0 hb x)) hr)
    have hi' : (∫ x, u x ^ p ∂ρ) ≤ ((1+r*q)*s)^p := by
      rw [mul_rpow (by positivity : 0 ≤ 1+r*q) hs]
      exact (maxStep_tilt_lp h hp hr hz hf h0 hb).trans
        (mul_le_mul_of_nonneg_left hi (rpow_nonneg (by positivity) _))
    have hb1 (x) : |f x| ≤ 1 := (hb x).trans ((le_mul_of_one_le_left
      ((abs_nonneg _).trans (hb x)) (one_le_pow₀
        (le_add_of_nonneg_right hr : 1 ≤ 1+r))).trans hB)
    refine (recordExp_step ρ μ hz hF hl n k hf h0 hb1).trans
      ((ih hu hn hb' ?_ (by positivity) hi').trans_eq ?_)
    · rw [pow_succ,mul_assoc] at hB
      exact hB
    · simp only [pow_succ,mul_assoc,r]

/-- The L² case uses N² bins for an order-one exponential moment. -/
theorem recordExp_small_set (h : (ρ ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hl : BirthBound μ D Q z F) (n k : ℕ)
    {A : Set X} (hA : MeasurableSet A) (hb : ρ.real A ≤ (1/population n)^2) :
    (∫ ζ, exp (recordSum z (A.indicator 1) (Slice.past z F k ζ) /
      (1+2/(n+1:ℝ)*2)^k) ∂directLaw ρ μ n) ≤ exp 2 := by
  let r := 2/(n+1:ℝ)
  let K := (1+r*2)^k
  have hr : 0 ≤ r := by unfold r; positivity
  have hK : 0 < K := by unfold K; positivity
  have hN : 0 < population n := by unfold population; positivity
  let g : X → ℝ := A.indicator 1
  let u (x) := g x / K
  have hu : Measurable u := (measurable_const.indicator hA).div_const _
  have hn : 0 ≤ u := fun x => div_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) hK.le
  have hb' (x) : |u x| ≤ 1/K := by
    rw [abs_of_nonneg (hn x)]
    exact div_le_div_of_nonneg_right (by simp [g,Set.indicator]; split <;> simp) hK.le
  have hB : (1+r)^k * (1/K) ≤ 1 := by
    rw [mul_one_div,div_le_one hK]
    exact pow_le_pow_left₀ (by positivity) (by linarith : 1+r ≤ 1+r*2) _
  have hi : (∫ x, u x ^ (2:ℝ) ∂ρ) ≤ ((1/population n)/K) ^ (2:ℝ) := by
    have he (x) : u x ^ (2:ℝ) = g x / K^2 := by
      rw [Real.rpow_two]
      by_cases h : x ∈ A <;> simp [u,g,h]
    simp_rw [he]
    rw [integral_div,Real.rpow_two,div_pow]
    unfold g
    rw [integral_indicator_one hA]
    exact div_le_div_of_nonneg_right hb (by positivity)
  have hm := recordExp_lp ρ μ h Real.HolderConjugate.two_two hz hF hl n k hu hn hb'
    hB (by positivity) hi
  have he (t : Slice.Past X n k) : recordSum z u t = recordSum z g t / K := by
    simp only [recordSum,u,← Finset.sum_div,add_div]
  simp_rw [he] at hm
  exact hm.trans_eq (congrArg exp (show 2 * population n * (K * (1/population n/K)) = 2 by
    field_simp))

end ParticleReview.Growing
