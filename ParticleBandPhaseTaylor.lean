module

public import BirthCharacteristic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-! # Conditional Gaussian comparison for a bounded centred variable

The variable is bounded by `B`, conditionally centred, and compared with
a Gaussian factor of proxy variance `b`. The cubic term retains the
conditional second moment, so the error is controlled by the mean
distance of the conditional second moment from `b`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real
namespace ParticleReview.Shrinking

private theorem phase_taylor {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {X : Ω → ℝ} (hX : Measurable X) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ ω, |X ω| ≤ B)
    (hz : μ[X | m] =ᵐ[μ] 0) {t s : ℝ} (ht : |t| ≤ s) (hs : s*B ≤ 1) :
    ∀ᵐ ω ∂μ, ‖μ[fun x => Complex.exp ((t * X x : ℝ) * Complex.I) | m] ω -
      (1 - (t^2/2 : ℝ) * (μ[X * X | m] ω : ℂ))‖ ≤ 3*s^3*B * μ[X * X | m] ω := by
  let a : ℂ := t * Complex.I
  let b : ℂ := -((t^2/2 : ℝ) : ℂ)
  let L := ContinuousLinearMap.toSpanSingleton ℝ a
  let Q := ContinuousLinearMap.toSpanSingleton ℝ b
  let P := (fun _ : Ω => (1 : ℂ)) + L ∘ X + Q ∘ (X * X)
  let E := fun x => Complex.exp ((t * X x : ℝ) * Complex.I)
  have hi : Integrable X μ := .of_bound hX.aestronglyMeasurable B (ae_of_all _ hb)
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
  have hrem (x : Ω) : ‖(E-P) x‖ ≤ 3*s^3*B * (X * X) x := by
    let z : ℂ := (t * X x : ℝ) * Complex.I
    have hnorm : ‖z‖ = |t| * |X x| := by simp [z]
    have h3 : ‖z‖ ≤ s*B := by
      rw [hnorm]; exact mul_le_mul ht (hb x) (abs_nonneg _) hs0
    have h1 : ‖z‖ ≤ 1 := h3.trans hs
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
    refine (mul_le_mul (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))
      ((exp_le_exp.mpr h1).trans exp_one_lt_three.le) (exp_nonneg _) (by positivity)).trans_eq (by ring)
  have h := condExp_mono (m := m) (hiE.sub hiP).norm (hi₂.const_mul (3*s^3*B)) (ae_of_all _ hrem)
  filter_upwards [norm_condExp_le (μ := μ) (m := m) (E-P), h,
    condExp_smul (μ := μ) (3*s^3*B) (X*X) m,
    condExp_sub hiE hiP m, hP] with x h₁ h₂ h₃ h₄ h₅
  rw [h₄, Pi.sub_apply, h₅] at h₁
  exact (h₁.trans h₂).trans_eq h₃

private theorem phase_compare {v b t s B : ℝ} {z : ℂ}
    (hB : 0 ≤ B) (hb : 0 ≤ b) (ht : |t| ≤ s) (hs : s*B ≤ 1) (hsmall : s^2*b ≤ 1)
    (hz : ‖z - (1 - (t^2/2 : ℝ) * (v : ℂ))‖ ≤ 3*s^3*B*v) :
    ‖z - (exp (-(t^2/2)*b) : ℂ)‖ ≤ 4*s^2*(|v-b| + (s*B+s^2*b)*b) := by
  have hs0 := (abs_nonneg _).trans ht
  have ht2 : t^2 ≤ s^2 := by rw [← sq_abs]; gcongr
  have hw0 : 0 ≤ t^2*b := by positivity
  have hw : t^2*b ≤ s^2*b := mul_le_mul_of_nonneg_right ht2 hb
  have he : |exp (-(t^2/2)*b) - 1 - (-(t^2/2)*b)| ≤ (s^2*b)^2/4 := by
    refine (abs_exp_sub_one_sub_id_le ?_).trans ?_
    · rw [abs_le]; constructor <;> linarith only [hw0,hw,hsmall]
    · rw [show (-(t^2/2)*b)^2 = (t^2*b)^2/4 by ring]
      linarith only [pow_le_pow_left₀ hw0 hw 2]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hz
    (show _ ≤ s^2/2*|v-b| + (s^2*b)^2/4 from ?_)).trans ?_)
  · rw [← Complex.ofReal_one,← Complex.ofReal_mul,← Complex.ofReal_sub,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    rw [show 1 - t^2/2*v - exp (-(t^2/2)*b) =
       -(t^2/2)*(v-b) - (exp (-(t^2/2)*b)-1-(-(t^2/2)*b)) by ring]
    refine (abs_sub ..).trans (add_le_add ?_ he)
    rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ t^2 / 2)]
    exact mul_le_mul_of_nonneg_right (by linarith only [ht2]) (abs_nonneg _)
  · have hv' : v ≤ |v-b| + b := by linarith only [le_abs_self (v-b)]
    have h1 := mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ 3*s^3*B)
    have h2 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ s^2*|v-b|)
    linarith only [h1,h2,show 0 ≤ s^2*|v-b| by positivity,show 0 ≤ s^3*B*b by positivity,
      show 0 ≤ s^4*b^2 by positivity]

/-- One conditional characteristic factor for a bounded conditionally
centred variable. The proxy variance is `b`, the bound on the variable
is `B`, and `s` bounds the argument in absolute value. -/
theorem band_phase_step {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {X : Ω → ℝ} (hX : Measurable X) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ ω, |X ω| ≤ B)
    (hz : μ[X | m] =ᵐ[μ] 0) {t s b : ℝ} (ht : |t| ≤ s) (hs : s*B ≤ 1)
    (hb0 : 0 ≤ b) (hsmall : s^2*b ≤ 1) :
    (∫ ω, ‖μ[fun x => Complex.exp ((t * X x : ℝ) * Complex.I) | m] ω -
      (exp (-(t^2/2)*b) : ℂ)‖ ∂μ) ≤
        4*s^2*((∫ ω, |μ[X * X | m] ω-b| ∂μ) + (s*B+s^2*b)*b) := by
  have hu : Integrable (fun ω => |μ[X * X | m] ω - b|) μ :=
    (integrable_condExp.sub (integrable_const _)).abs
  rw [← show (∫ _ : Ω, (s*B+s^2*b)*b ∂μ) = (s*B+s^2*b)*b by simp,
    ← integral_add hu (integrable_const _),← integral_const_mul]
  refine integral_mono_ae (integrable_condExp.sub (integrable_const _)).norm
    ((hu.add (integrable_const _)).const_mul _) ?_
  filter_upwards [phase_taylor hm hX hB hb hz ht hs] with x he
  exact phase_compare hB hb0 ht hs hsmall he

/-- The unconditional characteristic function of a bounded centred
variable, obtained from `band_phase_step` at the trivial σ-algebra. -/
theorem band_phase_initial {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ ω, |X ω| ≤ B)
    (hz : ∫ x, X x ∂μ = 0) {t s b : ℝ} (ht : |t| ≤ s) (hs : s*B ≤ 1)
    (hb0 : 0 ≤ b) (hsmall : s^2*b ≤ 1) :
    ‖(∫ x, Complex.exp ((t * X x : ℝ) * Complex.I) ∂μ) - (exp (-(t^2/2)*b) : ℂ)‖ ≤
      4*s^2*(|(∫ x, (X x)^2 ∂μ)-b| + (s*B+s^2*b)*b) := by
  have h := band_phase_step (μ := μ) (m := ⊥) bot_le hX hB hb
    (by rw [condExp_bot]; exact ae_of_all _ fun _ => hz) ht hs hb0 hsmall
  rw [show (∫ x, (X x)^2 ∂μ) = ∫ x, X x * X x ∂μ from
    integral_congr_ae (ae_of_all _ fun x => pow_two (X x))]
  simpa [condExp_bot] using h

end ParticleReview.Shrinking
