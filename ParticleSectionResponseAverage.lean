module

public import ParticleSectionLimit

/-! # Averaging a pointwise response bound over a time window

A scalar Fubini and Markov estimate. A bounded jointly measurable family
which is small in probability at every time of a finite window has a small
time integral in probability.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
namespace ParticleReview.Growing

/-- If `|V s x| ≤ A` on `(0,H]` and `ρ {δ ≤ |V s ·|} ≤ p` at every `s ∈ (0,H]`, then
the time integral of `|V|` over `(0,H]` exceeds `ε` with probability at most
`H (δ + A p) / ε`. -/
theorem response_average {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] {H δ A p ε : ℝ} (hH : 0 ≤ H) (V : ℝ → Ω → ℝ)
    (hV : Measurable (Function.uncurry V))
    (hA : ∀ s ∈ Set.Ioc 0 H, ∀ x, |V s x| ≤ A)
    (hp : ∀ s ∈ Set.Ioc 0 H, ρ.real {x | δ ≤ |V s x|} ≤ p)
    (hδ : 0 ≤ δ) (hA0 : 0 ≤ A) (hε : 0 < ε) :
    ρ.real {x | ε ≤ ∫ s in Set.Ioc 0 H, |V s x|} ≤ H * (δ + A * p) / ε := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 H)
  let G : Ω × ℝ → ℝ := fun z => min |V z.2 z.1| A
  have hVs : Measurable (fun z : Ω × ℝ => V z.2 z.1) := hV.comp measurable_swap
  have hGm : Measurable G := (continuous_abs.measurable.comp hVs).min measurable_const
  have hG0 : ∀ z, 0 ≤ G z := fun z => le_min (abs_nonneg _) hA0
  have hGb : ∀ z, ‖G z‖ ≤ A := by
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 z)]
    exact min_le_right _ _
  have hG : Integrable G (ρ.prod ν) :=
    Integrable.of_bound hGm.aestronglyMeasurable A (Eventually.of_forall hGb)
  have hF : ∀ x, ∫ s in Set.Ioc 0 H, |V s x| = ∫ s, G (x, s) ∂ν := by
    intro x
    exact setIntegral_congr_fun measurableSet_Ioc
      (fun s hs => (min_eq_left (hA s hs x)).symm)
  have hFi : Integrable (fun x => ∫ s, G (x, s) ∂ν) ρ := hG.integral_prod_left
  have hF0 : ∀ x, 0 ≤ ∫ s, G (x, s) ∂ν := fun x => integral_nonneg (fun s => hG0 (x, s))
  have hmarkov : ε * ρ.real {x | ε ≤ ∫ s, G (x, s) ∂ν} ≤ ∫ x, ∫ s, G (x, s) ∂ν ∂ρ :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hF0) hFi ε
  have hswap : ∫ x, ∫ s, G (x, s) ∂ν ∂ρ = ∫ s, ∫ x, G (x, s) ∂ρ ∂ν :=
    integral_integral_swap (f := fun x s => G (x, s)) hG
  have hinner : ∀ s ∈ Set.Ioc 0 H, ∫ x, G (x, s) ∂ρ ≤ δ + A * p := by
    intro s hs
    have hVx : Measurable (fun x : Ω => V s x) := hV.comp measurable_prodMk_left
    have hS : MeasurableSet {x | δ ≤ |V s x|} :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp hVx)
    have hpt : ∀ x, G (x, s) ≤
        δ + A * ({x | δ ≤ |V s x|}.indicator (fun _ : Ω => (1 : ℝ)) x) := by
      intro x
      have h1 : G (x, s) ≤ |V s x| := min_le_left _ _
      have h2 : G (x, s) ≤ A := min_le_right _ _
      by_cases hx : δ ≤ |V s x|
      · rw [Set.indicator_of_mem (show x ∈ {x | δ ≤ |V s x|} from hx)]
        linarith
      · rw [Set.indicator_of_notMem (show x ∉ {x | δ ≤ |V s x|} from hx)]
        linarith [not_le.mp hx]
    have hGs : Integrable (fun x => G (x, s)) ρ :=
      Integrable.of_bound (hGm.comp measurable_prodMk_right).aestronglyMeasurable A
        (Eventually.of_forall fun x => hGb (x, s))
    have hI : Integrable
        (fun x => {x | δ ≤ |V s x|}.indicator (fun _ : Ω => (1 : ℝ)) x) ρ :=
      (integrable_const (1 : ℝ)).indicator hS
    have hint : Integrable
        (fun x => δ + A * ({x | δ ≤ |V s x|}.indicator (fun _ : Ω => (1 : ℝ)) x)) ρ :=
      (integrable_const δ).add (hI.const_mul A)
    have hval : ∫ x, (δ + A * ({x | δ ≤ |V s x|}.indicator (fun _ : Ω => (1 : ℝ)) x)) ∂ρ
        = δ + A * ρ.real {x | δ ≤ |V s x|} := by
      rw [integral_add (integrable_const δ) (hI.const_mul A), integral_const_mul,
        integral_indicator_const (1 : ℝ) hS]
      simp
    calc ∫ x, G (x, s) ∂ρ
        ≤ ∫ x, (δ + A * ({x | δ ≤ |V s x|}.indicator (fun _ : Ω => (1 : ℝ)) x)) ∂ρ :=
          integral_mono hGs hint hpt
      _ = δ + A * ρ.real {x | δ ≤ |V s x|} := hval
      _ ≤ δ + A * p := by
          have := mul_le_mul_of_nonneg_left (hp s hs) hA0
          linarith
  have houter : ∫ s, ∫ x, G (x, s) ∂ρ ∂ν ≤ H * (δ + A * p) := by
    have hle : ∫ s, ∫ x, G (x, s) ∂ρ ∂ν ≤ ∫ _s, (δ + A * p) ∂ν :=
      integral_mono_ae hG.integral_prod_right (integrable_const _)
        ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hinner))
    have hc : ∫ _s, (δ + A * p) ∂ν = H * (δ + A * p) := by
      change ∫ _s in Set.Ioc 0 H, (δ + A * p) = H * (δ + A * p)
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hH]
      simp
    exact hle.trans hc.le
  have hset : {x | ε ≤ ∫ s in Set.Ioc 0 H, |V s x|} = {x | ε ≤ ∫ s, G (x, s) ∂ν} := by
    ext x
    simp only [Set.mem_ofPred_eq, hF x]
  rw [hset, le_div_iff₀ hε]
  calc ρ.real {x | ε ≤ ∫ s, G (x, s) ∂ν} * ε
      = ε * ρ.real {x | ε ≤ ∫ s, G (x, s) ∂ν} := mul_comm _ _
    _ ≤ ∫ x, ∫ s, G (x, s) ∂ν ∂ρ := hmarkov
    _ = ∫ s, ∫ x, G (x, s) ∂ρ ∂ν := hswap
    _ ≤ H * (δ + A * p) := houter

end ParticleReview.Growing
