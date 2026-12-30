module

public import ParticleSectionResponse

/-! # Transfer of scaled means and covariances through small moment gaps

Two triangular arrays on unrelated probability spaces have first moments and
one cross moment differing by `o(1/N)`. A root-scale centring of the first
mean and the limit of the scaled covariance then pass from one array to the
other. The product of the means is split with one bounded factor from each
array. No joint convergence is assumed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
namespace ParticleReview.Growing

/-- A uniformly bounded sequence times a vanishing sequence vanishes. -/
private theorem bounded_mul_vanishing {u v : ℕ → ℝ} {K : ℝ} (hu : ∀ n, |u n| ≤ K)
    (hv : Tendsto v atTop (𝓝 0)) : Tendsto (fun n => u n * v n) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => K * |v n|) atTop (𝓝 0) := by
    have := (hv.abs).const_mul K
    simpa using this
  refine squeeze_zero_norm (fun n => ?_) h0
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hu n) (abs_nonneg _)

/-- The mean of a uniformly bounded function under a probability measure. -/
private theorem abs_integral_le_bound {A : Type} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {u : A → ℝ} {K : ℝ} (hu : ∀ x, |u x| ≤ K) :
    |∫ x, u x ∂μ| ≤ K := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := u) (C := K)
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hu x)
  simpa [Real.norm_eq_abs] using h

/-- Root-scale centring of the first mean and the limit of the scaled
covariance transfer through `o(1/N)` gaps in the two first moments and the
cross moment. -/
theorem section_moment_gap {U V : ℕ → Type} [∀ n, MeasurableSpace (U n)]
    [∀ n, MeasurableSpace (V n)] {P : ∀ n, Measure (U n)} {Q : ∀ n, Measure (V n)}
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    {f g : ∀ n, U n → ℝ} {a b : ∀ n, V n → ℝ} {t C : ℝ}
    (hf : ∀ n, MemLp (f n) 2 (P n)) (hg : ∀ n, MemLp (g n) 2 (P n))
    (ha : ∀ n, MemLp (a n) 2 (Q n)) (hb : ∀ n, MemLp (b n) 2 (Q n))
    (bf : ∃ K : ℝ, ∀ n x, |f n x| ≤ K) (bb : ∃ K : ℝ, ∀ n x, |b n x| ≤ K)
    (h1 : Tendsto (fun n => population n *
      ((∫ x, f n x ∂P n) - ∫ x, a n x ∂Q n)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => population n *
      ((∫ x, g n x ∂P n) - ∫ x, b n x ∂Q n)) atTop (𝓝 0))
    (h3 : Tendsto (fun n => population n *
      ((∫ x, f n x * g n x ∂P n) - ∫ x, a n x * b n x ∂Q n)) atTop (𝓝 0))
    (hm : Tendsto (fun n => Real.sqrt (population n) *
      ((∫ x, f n x ∂P n) - t)) atTop (𝓝 0))
    (hc : Tendsto (fun n => population n * covariance (f n) (g n) (P n)) atTop (𝓝 C)) :
    Tendsto (fun n => Real.sqrt (population n) *
      ((∫ x, a n x ∂Q n) - t)) atTop (𝓝 0) ∧
    Tendsto (fun n => population n * covariance (a n) (b n) (Q n)) atTop (𝓝 C) := by
  obtain ⟨Kf, hKf⟩ := bf
  obtain ⟨Kb, hKb⟩ := bb
  have hN : ∀ n, 2 ≤ population n := fun n => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    unfold population
    linarith
  have hIf : ∀ n, |∫ x, f n x ∂P n| ≤ Kf := fun n => abs_integral_le_bound (hKf n)
  have hIb : ∀ n, |∫ x, b n x ∂Q n| ≤ Kb := fun n => abs_integral_le_bound (hKb n)
  constructor
  · have hs : Tendsto (fun n => Real.sqrt (population n) *
        ((∫ x, f n x ∂P n) - ∫ x, a n x ∂Q n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp h1)
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (by linarith [hN n])]
      exact Real.sqrt_le_iff.mpr ⟨by linarith [hN n], by nlinarith [hN n]⟩
    have h := hm.sub hs
    simp only [sub_zero] at h
    refine h.congr fun n => ?_
    ring
  · have e : ∀ n, population n * covariance (a n) (b n) (Q n) =
        population n * covariance (f n) (g n) (P n)
          - population n * ((∫ x, f n x * g n x ∂P n) - ∫ x, a n x * b n x ∂Q n)
          + (∫ x, f n x ∂P n) * (population n * ((∫ x, g n x ∂P n) - ∫ x, b n x ∂Q n))
          + (∫ x, b n x ∂Q n) *
            (population n * ((∫ x, f n x ∂P n) - ∫ x, a n x ∂Q n)) := fun n => by
      rw [covariance_eq_sub (ha n) (hb n), covariance_eq_sub (hf n) (hg n)]
      simp only [Pi.mul_apply]
      ring
    have h := ((hc.sub h3).add (bounded_mul_vanishing hIf h2)).add
      (bounded_mul_vanishing hIb h1)
    simp only [sub_zero, add_zero] at h
    exact h.congr fun n => (e n).symm

end ParticleReview.Growing
