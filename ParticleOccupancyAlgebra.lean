module

public import Challenge

/-! # Deterministic algebra behind the occupancy criterion

Notation for the moving-set criterion at the first strict evidence stop.
With `N` the population, `L = log (1 / δ)`, `R = 1 + max 0 (L - log N)`,
`I(a) = {z < a / (N R)}` and a deterministic Borel set `D`, read

* `A a n = N R π(D ∩ I(a))`, the scaled mass of the set inside the cut,
* `B a n = N R π(I(a) \ D)`, the scaled mass missing from the cut,
* `X n = L / R`, so that `A a n * X n = N L π(D ∩ I(a))`.

The uniform rank law gives `A a n + B a n = a` eventually, and the
criterion is `B a n * exp (-(A a n * X n)) → 0` for every fixed `a > 0`.

`occupancy_alternative` says the criterion forces, for any two fixed cuts
`a, b`, either a large exponent at `a` or a small rescaled complement
`N L π(I(b) \ D)` at `b`. `occupancy_vanish` is the converse direction for
one cut: such an alternative gives the vanishing product. Nothing here is
probabilistic. -/

@[expose] public section
open Filter Topology
namespace ParticleReview.Shrinking

/-- If the criterion holds at every cut then, at any two fixed cuts `a, b`
and any fixed `K, η > 0`, eventually either the exponent at `a` is at
least `K` or the complement at `b` times `X` is at most `η`.

When `A a n * X n < K` the criterion at `a` gives `B a n < a / 2`, hence
`a / 2 < A a n` and `X n ≤ 2 K / a`. The exponent at `b` is then at most
`2 b K / a`, so the criterion at `b` bounds `B b n` itself. Nonnegativity
of `A` is not needed. -/
theorem occupancy_alternative {A B : ℝ → ℕ → ℝ} {X : ℕ → ℝ}
    (hB : ∀ a n, 0 ≤ B a n)
    (hX : ∀ᶠ n in atTop, 0 ≤ X n)
    (hsum : ∀ a, 0 < a → ∀ᶠ n in atTop, A a n + B a n = a)
    (hlim : ∀ a, 0 < a →
      Tendsto (fun n => B a n * Real.exp (-(A a n * X n))) atTop (𝓝 0))
    {a b K η : ℝ} (ha : 0 < a) (hb : 0 < b) (hK : 0 < K) (hη : 0 < η) :
    ∀ᶠ n in atTop, K ≤ A a n * X n ∨ B b n * X n ≤ η := by
  have h1 : ∀ᶠ n in atTop,
      B a n * Real.exp (-(A a n * X n)) < a / 2 * Real.exp (-K) :=
    (hlim a ha).eventually (gt_mem_nhds (by positivity))
  have hε : 0 < η * (a / (2 * K)) * Real.exp (-(b * (2 * K / a))) := by
    positivity
  have h2 : ∀ᶠ n in atTop, B b n * Real.exp (-(A b n * X n)) <
      η * (a / (2 * K)) * Real.exp (-(b * (2 * K / a))) :=
    (hlim b hb).eventually (gt_mem_nhds hε)
  filter_upwards [h1, h2, hX, hsum a ha, hsum b hb] with n h1 h2 hXn hsa hsb
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  obtain ⟨hlt, hgt⟩ := hcon
  have hexp : Real.exp (-K) ≤ Real.exp (-(A a n * X n)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hBa : B a n < a / 2 := by
    by_contra h
    rw [not_lt] at h
    have : a / 2 * Real.exp (-K) ≤ B a n * Real.exp (-(A a n * X n)) :=
      mul_le_mul h hexp (Real.exp_pos _).le (hB a n)
    linarith
  have hAa : a / 2 ≤ A a n := by linarith
  have hXle : X n ≤ 2 * K / a := by
    have : a / 2 * X n ≤ A a n * X n := mul_le_mul_of_nonneg_right hAa hXn
    rw [le_div_iff₀ ha]
    linarith
  have hAb : A b n ≤ b := by linarith [hB b n]
  have hAX : A b n * X n ≤ b * (2 * K / a) := mul_le_mul hAb hXle hXn hb.le
  have hexp2 : Real.exp (-(b * (2 * K / a))) ≤ Real.exp (-(A b n * X n)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hBb : B b n * Real.exp (-(b * (2 * K / a))) <
      η * (a / (2 * K)) * Real.exp (-(b * (2 * K / a))) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexp2 (hB b n)) h2
  have hBb' : B b n < η * (a / (2 * K)) :=
    lt_of_mul_lt_mul_right hBb (Real.exp_pos _).le
  have hfin : B b n * X n ≤ η * (a / (2 * K)) * (2 * K / a) :=
    mul_le_mul hBb'.le hXle hXn (by positivity)
  have e : η * (a / (2 * K)) * (2 * K / a) = η := by field_simp
  linarith

/-- A bounded nonnegative sequence `Y` times `exp (-Z)` vanishes as soon as
`Z` exceeds every fixed level wherever `Y` stays above a fixed level. Read
`Y n = B a n` and `Z n = A a n * X n`. -/
theorem occupancy_vanish {Y Z : ℕ → ℝ} {a : ℝ}
    (hY : ∀ n, 0 ≤ Y n) (hZ : ∀ᶠ n in atTop, 0 ≤ Z n)
    (hYa : ∀ᶠ n in atTop, Y n ≤ a)
    (h : ∀ η K : ℝ, 0 < η → 0 < K → ∀ᶠ n in atTop, η ≤ Y n → K < Z n) :
    Tendsto (fun n => Y n * Real.exp (-Z n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hK : 0 < (|a| + 1) / ε := by positivity
  filter_upwards [hZ, hYa, h (ε / 2) ((|a| + 1) / ε) (by positivity) hK]
    with n hZn hYn hn
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (hY n) (Real.exp_pos _).le)]
  by_cases hc : ε / 2 ≤ Y n
  · have hKZ := hn hc
    have h1 : Real.exp (-Z n) ≤ Real.exp (-((|a| + 1) / ε)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-((|a| + 1) / ε)) ≤ ((|a| + 1) / ε + 1)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity)
        (Real.add_one_le_exp ((|a| + 1) / ε))
    have h3 : Y n * Real.exp (-Z n) ≤ |a| * ((|a| + 1) / ε + 1)⁻¹ :=
      mul_le_mul (hYn.trans (le_abs_self a)) (h1.trans h2)
        (Real.exp_pos _).le (abs_nonneg a)
    have h4 : |a| * ((|a| + 1) / ε + 1)⁻¹ < ε := by
      rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
      have e : ε * ((|a| + 1) / ε + 1) = |a| + 1 + ε := by field_simp
      linarith
    linarith
  · rw [not_le] at hc
    have h5 : Y n * Real.exp (-Z n) ≤ Y n * 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith))
        (hY n)
    linarith

end ParticleReview.Shrinking
