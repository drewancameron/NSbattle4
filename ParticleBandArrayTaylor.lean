module

public import BirthCharacteristic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-! # Conditional Gaussian comparison for a rare indicator

The cubic term retains the conditional second moment. This is needed
when the expected number of hits tends to infinity arbitrarily slowly.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real
namespace ParticleReview.Shrinking

private theorem array_taylor {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {X : Ω → ℝ} (hX : Measurable X) (hb : ∀ ω, |X ω| ≤ 2)
    (hz : μ[X | m] =ᵐ[μ] 0) {t s : ℝ} (ht : |t| ≤ s) (hs : s ≤ 1/2) :
    ∀ᵐ ω ∂μ, ‖μ[fun x => Complex.exp ((t * X x : ℝ) * Complex.I) | m] ω -
      (1 - (t^2/2 : ℝ) * (μ[X * X | m] ω : ℂ))‖ ≤ 6*s^3 * μ[X * X | m] ω := by
  let a : ℂ := t * Complex.I
  let b : ℂ := -((t^2/2 : ℝ) : ℂ)
  let L := ContinuousLinearMap.toSpanSingleton ℝ a
  let Q := ContinuousLinearMap.toSpanSingleton ℝ b
  let P := (fun _ : Ω => (1 : ℂ)) + L ∘ X + Q ∘ (X * X)
  let E := fun x => Complex.exp ((t * X x : ℝ) * Complex.I)
  have hi : Integrable X μ := .of_bound hX.aestronglyMeasurable 2 (ae_of_all _ hb)
  have hi₂ : Integrable (X * X) μ := hi.bdd_mul hX.aestronglyMeasurable (ae_of_all _ hb)
  have hi₁ := (integrable_const (μ := μ) (1 : ℂ)).add (L.integrable_comp hi)
  have hiP : Integrable P μ := hi₁.add (Q.integrable_comp hi₂)
  have hiE : Integrable E μ := by
    apply Integrable.of_bound (C := 1)
    · exact (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp (hX.const_mul t)).mul_const _)).aestronglyMeasurable
    · exact ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le
  have hP : μ[P | m] =ᵐ[μ] (fun x => 1 - (t^2/2 : ℝ) * (μ[X * X | m] x : ℂ)) := by
    filter_upwards [condExp_add hi₁ (Q.integrable_comp hi₂) m,
      condExp_add (integrable_const (μ := μ) (1 : ℂ)) (L.integrable_comp hi) m,
      L.comp_condExp_comm (m := m) hi, Q.comp_condExp_comm (m := m) hi₂, hz] with x h₁ h₂ h₃ h₄ hx
    change μ[P | m] x = _ + _ at h₁
    simp only [Function.comp_def] at h₃ h₄
    rw [h₁, h₂, Pi.add_apply, condExp_const hm, ← h₃, ← h₄]
    change μ[X | m] x = 0 at hx
    simp [hx, L, Q, b, Complex.real_smul]
    ring
  have hs0 := (abs_nonneg t).trans ht
  have hrem (x : Ω) : ‖(E-P) x‖ ≤ 6*s^3 * (X * X) x := by
    let z : ℂ := (t * X x : ℝ) * Complex.I
    have hnorm : ‖z‖ = |t| * |X x| := by simp [z]
    have h1 : ‖z‖ ≤ 1 := by
      rw [hnorm]
      exact (mul_le_mul ht (hb x) (abs_nonneg _) hs0).trans (by linarith)
    have heq : P x = ∑ j ∈ Finset.range 3, z^j / j.factorial := by
      simp [P, L, Q, a, b, z, Complex.real_smul, Finset.sum_range_succ, Nat.factorial]
      ring_nf
      simp [Complex.I_sq]
      ring
    change ‖Complex.exp z - P x‖ ≤ _
    rw [heq,Pi.mul_apply]
    apply (Complex.norm_exp_sub_sum_le_norm_mul_exp z 3).trans
    have h2 : ‖z‖^2 ≤ s^2 * X x ^ 2 := by
      rw [hnorm,mul_pow,sq_abs (X x)]
      gcongr
    rw [pow_succ]
    have h3 : ‖z‖ ≤ 2*s := by
      rw [hnorm,mul_comm 2]; exact mul_le_mul ht (hb x) (abs_nonneg _) hs0
    refine (mul_le_mul (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))
      ((exp_le_exp.mpr h1).trans exp_one_lt_three.le) (exp_nonneg _) (by positivity)).trans_eq (by ring)
  have h := condExp_mono (m := m) (hiE.sub hiP).norm (hi₂.const_mul (6*s^3)) (ae_of_all _ hrem)
  filter_upwards [norm_condExp_le (μ := μ) (m := m) (E-P), h,
    condExp_smul (μ := μ) (6*s^3) (X*X) m,
    condExp_sub hiE hiP m, hP] with x h₁ h₂ h₃ h₄ h₅
  rw [h₄, Pi.sub_apply, h₅] at h₁
  exact (h₁.trans h₂).trans_eq h₃

private theorem array_compare {p b t s B : ℝ} {z : ℂ}
    (hp : |p| ≤ 1) (hb : 0 ≤ b) (hbB : b ≤ B) (hB : B ≤ 1)
    (ht : |t| ≤ s) (hs : s ≤ 1/2)
    (hz : ‖z - (1 - (t^2/2 : ℝ) * ((p - p*p : ℝ) : ℂ))‖ ≤ 6*s^3*(p-p*p)) :
    ‖z - (exp (-(t^2/2)*b) : ℂ)‖ ≤ 10*s^2*(|p-b| + (s+B)*B) := by
  have hs0 := (abs_nonneg _).trans ht
  have hB0 := hb.trans hbB
  have ht2 : t^2 ≤ s^2 := by rw [← sq_abs]; gcongr
  have ht1 : t^2/2 ≤ 1 := by nlinarith
  have hb1 := hbB.trans hB
  have he : |exp (-(t^2/2)*b) - 1 - (-(t^2/2)*b)| ≤ s^2*B^2 := by
    refine (abs_exp_sub_one_sub_id_le ?_).trans ?_
    · rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ t^2/2),abs_of_nonneg hb]
      exact (mul_le_of_le_one_left hb ht1).trans hb1
    · rw [mul_pow,neg_sq]
      have ht3 : (t^2/2)^2 ≤ s^2 := (pow_le_of_le_one (by positivity) ht1
        (by decide : 2 ≠ 0)).trans (by nlinarith)
      gcongr
  have hv : |p-p*p-b| ≤ 3*|p-b|+B^2 := by
    have hv' : |(p-b)*(p+b)| ≤ |p-b| * 2 := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (abs_add_le ..).trans (by rw [abs_of_nonneg hb]; linarith)
    rw [show p-p*p-b = (p-b) - (p-b)*(p+b) - b^2 by ring]
    refine (abs_sub ..).trans ((add_le_add (abs_sub ..) le_rfl).trans ?_)
    rw [abs_of_nonneg (sq_nonneg b)]
    linarith only [hv',pow_le_pow_left₀ hb hbB 2]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hz
    (show _ ≤ s^2*(3*|p-b|+B^2) + s^2*B^2 from ?_)).trans ?_)
  · rw [show (1 : ℂ) - (t^2/2 : ℝ) * ((p - p*p : ℝ) : ℂ) =
        ↑(1 - t^2/2*(p-p*p) : ℝ) by push_cast; rfl,
        ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    rw [show 1 - t^2/2*(p-p*p) - exp (-(t^2/2)*b) =
       -(t^2/2)*(p-p*p-b) - (exp (-(t^2/2)*b)-1-(-(t^2/2)*b)) by ring]
    refine (abs_sub ..).trans (add_le_add ?_ he)
    rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ t^2 / 2)]
    exact mul_le_mul (by nlinarith : t^2 / 2 ≤ s^2) hv (abs_nonneg _) (sq_nonneg _)
  · have hv' : p-p*p ≤ |p-b| + B := by linarith only [le_abs_self (p-b),sq_nonneg p,hbB]
    have h1 := mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ 6*s^3)
    have h2 := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ s^2*|p-b|)
    linarith only [h1,h2,show 0 ≤ s^2*|p-b| by positivity,show 0 ≤ s^3*B by positivity,
      show 0 ≤ s^2*B^2 by positivity]

/-- One conditional characteristic factor. The proxy probability is
`b`, the actual conditional probability is `p`, and `s` bounds the
argument in absolute value. -/
theorem band_array_step {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {X p : Ω → ℝ} (hX : Measurable X) (hx : ∀ ω, |X ω| ≤ 2)
    (hz : μ[X | m] =ᵐ[μ] 0) (hv : μ[X * X | m] =ᵐ[μ] fun x => p x - p x * p x)
    (hp : ∀ x, |p x| ≤ 1) (hi : Integrable p μ)
    {b t s B : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hB : B ≤ 1)
    (ht : |t| ≤ s) (hs : s ≤ 1/2) :
    (∫ ω, ‖μ[fun x => Complex.exp ((t * X x : ℝ) * Complex.I) | m] ω -
      (exp (-(t^2/2)*b) : ℂ)‖ ∂μ) ≤
        10*s^2*((∫ ω, |p ω-b| ∂μ) + (s+B)*B) := by
  have hu : Integrable (fun ω => |p ω - b|) μ := (hi.sub (integrable_const _)).abs
  rw [← show (∫ _ : Ω, (s+B)*B ∂μ) = (s+B)*B by simp,
    ← integral_add hu (integrable_const _),← integral_const_mul]
  refine integral_mono_ae (integrable_condExp.sub (integrable_const _)).norm
    ((hu.add (integrable_const _)).const_mul _) ?_
  filter_upwards [array_taylor hm hX hx hz ht hs,hv] with x he he'
  rw [he'] at he
  exact array_compare (hp x) hb hbB hB ht hs he

end ParticleReview.Shrinking
