module

public import ParticleSectionMeanSquareTransfer

/-! # Chaining and adding rowwise mean square approximations

Both results follow from one estimate, `(a + b)^2 ≤ 2 * a^2 + 2 * b^2`,
applied to two rowwise errors whose second moments vanish. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology
namespace ParticleReview.Growing

/-- The sum of two rowwise errors with vanishing second moments has a
vanishing second moment. -/
private theorem square_add_zero {A : ℕ → Type} [∀ n, MeasurableSpace (A n)]
    {P : ∀ n, Measure (A n)} {X Y : ∀ n, A n → ℝ}
    (hx : ∀ n, MemLp (X n) 2 (P n)) (hy : ∀ n, MemLp (Y n) 2 (P n))
    (hx0 : Tendsto (fun n => ∫ x, (X n x)^2 ∂P n) atTop (𝓝 0))
    (hy0 : Tendsto (fun n => ∫ x, (Y n x)^2 ∂P n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, (X n x + Y n x)^2 ∂P n) atTop (𝓝 0) := by
  have h := (hx0.const_mul 2).add (hy0.const_mul 2)
  rw [mul_zero, add_zero] at h
  refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_) h
  have hx2 : Integrable (fun x => 2 * (X n x)^2) (P n) := (hx n).integrable_sq.const_mul 2
  have hy2 : Integrable (fun x => 2 * (Y n x)^2) (P n) := (hy n).integrable_sq.const_mul 2
  have hs : Integrable (fun x => (X n x + Y n x)^2) (P n) := ((hx n).add (hy n)).integrable_sq
  calc ∫ x, (X n x + Y n x)^2 ∂P n
      ≤ ∫ x, (2 * (X n x)^2 + 2 * (Y n x)^2) ∂P n :=
        integral_mono hs (hx2.add hy2) fun x => by
          show (X n x + Y n x)^2 ≤ 2 * (X n x)^2 + 2 * (Y n x)^2
          nlinarith [sq_nonneg (X n x - Y n x)]
    _ = 2 * ∫ x, (X n x)^2 ∂P n + 2 * ∫ x, (Y n x)^2 ∂P n := by
        rw [integral_add hx2 hy2, integral_const_mul, integral_const_mul]

/-- Rowwise mean square approximation is transitive. -/
theorem section_square_chain {A : ℕ → Type} [∀ n, MeasurableSpace (A n)]
    {P : ∀ n, Measure (A n)} [∀ n, IsProbabilityMeasure (P n)]
    {U V W : ∀ n, A n → ℝ}
    (hu : ∀ n, MemLp (U n) 2 (P n)) (hv : ∀ n, MemLp (V n) 2 (P n))
    (hw : ∀ n, MemLp (W n) 2 (P n))
    (huv : Tendsto (fun n => ∫ x, (U n x - V n x)^2 ∂P n) atTop (𝓝 0))
    (hvw : Tendsto (fun n => ∫ x, (V n x - W n x)^2 ∂P n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, (U n x - W n x)^2 ∂P n) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ∫ x, ((U n x - V n x) + (V n x - W n x))^2 ∂P n) atTop (𝓝 0) :=
    square_add_zero (X := fun n x => U n x - V n x) (Y := fun n x => V n x - W n x)
      (fun n => (hu n).sub (hv n)) (fun n => (hv n).sub (hw n)) huv hvw
  refine h.congr fun n => integral_congr_ae (ae_of_all _ fun x => ?_)
  show ((U n x - V n x) + (V n x - W n x))^2 = (U n x - W n x)^2
  ring

/-- Two rowwise mean square approximations add. -/
theorem section_square_sum {A : ℕ → Type} [∀ n, MeasurableSpace (A n)]
    {P : ∀ n, Measure (A n)} [∀ n, IsProbabilityMeasure (P n)]
    {U V W Z : ∀ n, A n → ℝ}
    (hu : ∀ n, MemLp (U n) 2 (P n)) (hv : ∀ n, MemLp (V n) 2 (P n))
    (hw : ∀ n, MemLp (W n) 2 (P n)) (hz : ∀ n, MemLp (Z n) 2 (P n))
    (huv : Tendsto (fun n => ∫ x, (U n x - V n x)^2 ∂P n) atTop (𝓝 0))
    (hwz : Tendsto (fun n => ∫ x, (W n x - Z n x)^2 ∂P n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, (U n x + W n x - (V n x + Z n x))^2 ∂P n) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ∫ x, ((U n x - V n x) + (W n x - Z n x))^2 ∂P n) atTop (𝓝 0) :=
    square_add_zero (X := fun n x => U n x - V n x) (Y := fun n x => W n x - Z n x)
      (fun n => (hu n).sub (hv n)) (fun n => (hw n).sub (hz n)) huv hwz
  refine h.congr fun n => integral_congr_ae (ae_of_all _ fun x => ?_)
  show ((U n x - V n x) + (W n x - Z n x))^2 = (U n x + W n x - (V n x + Z n x))^2
  ring

end ParticleReview.Growing
