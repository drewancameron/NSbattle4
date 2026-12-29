module

public import ParticleTimeMomentTransfer

/-! # Bias, mean square error and actual variance of a stopping time

Use the sign deterministic crossing minus physical time. The scale is
positive and may vary from row to row. Only eventual square integrability
is needed to move the centering outside the expectation.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
namespace ParticleReview.Shrinking

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {A : Type*} [MeasurableSpace A]

/-- All the conclusions of `time_moments_of_tail`, including square
integrability of the limit and of every sufficiently late row. -/
def TimeMoments (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Ω n → ℝ) (Q : Measure A) [IsProbabilityMeasure Q] (Y : A → ℝ) : Prop :=
  (∀ᶠ n in atTop, MemLp (X n) 2 (P n)) ∧ MemLp Y 2 Q ∧
  Tendsto (fun n => ∫ ω, X n ω ∂P n) atTop (𝓝 (∫ ω, Y ω ∂Q)) ∧
  Tendsto (fun n => ∫ ω, X n ω ^ 2 ∂P n) atTop (𝓝 (∫ ω, Y ω ^ 2 ∂Q)) ∧
  Tendsto (fun n => variance (X n) (P n)) atTop (𝓝 (variance Y Q))

variable {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {X : ∀ n, Ω n → ℝ} {Q : Measure A} [IsProbabilityMeasure Q] {Y : A → ℝ}

/-- Express the three limits in terms of the original observation.
The second limit uses the deterministic center and the variance uses
the actual row expectation. -/
theorem TimeMoments.scale {a t : ℕ → ℝ}
    (h : TimeMoments P (fun n ω => a n * (t n - X n ω)) Q Y) (ha : ∀ n, 0 < a n) :
    (∀ᶠ n in atTop, MemLp (X n) 2 (P n)) ∧ MemLp Y 2 Q ∧
    Tendsto (fun n => a n * (t n - ∫ ω, X n ω ∂P n)) atTop (𝓝 (∫ ω, Y ω ∂Q)) ∧
    Tendsto (fun n => (a n)^2 * ∫ ω, (t n - X n ω)^2 ∂P n) atTop (𝓝 (∫ ω, Y ω ^ 2 ∂Q)) ∧
    Tendsto (fun n => (a n)^2 * variance (X n) (P n)) atTop (𝓝 (variance Y Q)) := by
  obtain ⟨hi,hz,hm,hs,hv⟩ := h
  have hx : ∀ᶠ n in atTop, MemLp (X n) 2 (P n) := by
    filter_upwards [hi] with n hn
    refine ((memLp_const (t n)).sub (hn.const_mul (a n)⁻¹)).ae_eq (ae_of_all _ fun ω => ?_)
    change t n - (a n)⁻¹ * (a n * (t n - X n ω)) = X n ω
    rw [inv_mul_cancel_left₀ (ha n).ne',sub_sub_cancel]
  refine ⟨hx,hz,hm.congr' ?_,hs.congr ?_,hv.congr' ?_⟩
  · filter_upwards [hx] with n hn
    rw [integral_const_mul,integral_sub (integrable_const _) (hn.integrable one_le_two),
      integral_const,probReal_univ,one_smul]
  · intro n
    simp_rw [mul_pow,integral_const_mul]
  · filter_upwards [hx] with n hn
    rw [variance_const_mul,variance_const_sub hn.aestronglyMeasurable]

end ParticleReview.Shrinking
