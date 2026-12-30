module

public import ParticleSectionResponse

/-! # First and second moments under a rowwise mean square approximation

The error may be correlated with the approximating projection.
Cauchy–Schwarz bounds the mixed term using only second moments. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
namespace ParticleReview.Growing

variable {A : ℕ → Type} [∀ n, MeasurableSpace (A n)]
    {P : ∀ n, Measure (A n)} [∀ n, IsProbabilityMeasure (P n)]
    {Y Z : ∀ n, A n → ℝ} {V : ℝ}

omit [∀ n, IsProbabilityMeasure (P n)] in
private theorem square_cross_zero (hy : ∀ n, MemLp (Y n) 2 (P n))
    (hv : Tendsto (fun n => ∫ x, (Y n x)^2 ∂P n) atTop (𝓝 V))
    (hz : ∀ n, MemLp (Z n) 2 (P n))
    (he : Tendsto (fun n => ∫ x, (Z n x)^2 ∂P n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, Y n x * Z n x ∂P n) atTop (𝓝 0) := by
  have h := hv.sqrt.mul he.sqrt
  rw [Real.sqrt_zero, mul_zero] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
  refine (norm_integral_le_integral_norm _).trans ?_
  have hc := integral_mul_norm_le_Lp_mul_Lq (f := Y n) (g := Z n) (μ := P n)
    Real.HolderConjugate.two_two (by simpa using hy n) (by simpa using hz n)
  simpa only [norm_mul, Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs] using hc

/-- A centred projection with a converging second moment determines the
actual mean and variance of every rowwise mean square approximation. -/
theorem section_square_transfer
    (hy : ∀ n, MemLp (Y n) 2 (P n) ∧ (∫ x, Y n x ∂P n) = 0)
    (hv : Tendsto (fun n => ∫ x, (Y n x)^2 ∂P n) atTop (𝓝 V))
    (hz : ∀ n, MemLp (Z n) 2 (P n))
    (he : Tendsto (fun n => ∫ x, (Z n x - Y n x)^2 ∂P n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, Z n x ∂P n) atTop (𝓝 0) ∧
    Tendsto (fun n => variance (Z n) (P n)) atTop (𝓝 V) := by
  let E (n : ℕ) (x : A n) := Z n x - Y n x
  have hm (n) : MemLp (E n) 2 (P n) := (hz n).sub (hy n).1
  have hb : Tendsto (fun n => ∫ x, Z n x ∂P n) atTop (𝓝 0) := by
    have ht := square_cross_zero (Y := fun _ _ => 1) (V := 1)
      (fun _ => memLp_const _) (by simp) hm he
    refine ht.congr fun n => ?_
    simp only [one_mul, E, integral_sub ((hz n).integrable one_le_two)
      ((hy n).1.integrable one_le_two), (hy n).2, sub_zero]
  have hc := square_cross_zero (fun n => (hy n).1) hv hm he
  have hl := ((hv.add (hc.const_mul 2)).add he).sub (hb.pow 2)
  rw [mul_zero, add_zero, add_zero, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero] at hl
  refine ⟨hb,hl.congr fun n => ?_⟩
  have hi : Integrable (fun x => 2 * (Y n x * E n x)) (P n) :=
    ((hy n).1.integrable_mul (hm n)).const_mul 2
  have hi' : Integrable (fun x => (Y n x)^2 + 2 * (Y n x * E n x)) (P n) :=
    (hy n).1.integrable_sq.add hi
  have he' : Integrable (fun x => (Z n x - Y n x)^2) (P n) := (hm n).integrable_sq
  rw [variance_eq_sub (hz n), ← integral_const_mul, ← integral_add (hy n).1.integrable_sq hi,
    ← integral_add hi' he']
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp only [E, Pi.pow_apply]; ring

end ParticleReview.Growing
