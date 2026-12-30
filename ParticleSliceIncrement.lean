module

public import ParticleSlicePotential

/-! # Expected increment until the first positive deletion

For each order and parent slot separately, a positive deletion pays at
least one. Otherwise the increment is exactly the indicator of a positive
birth. After payment the potential remains constant.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
open scoped Classical
namespace ParticleReview.Slice
open Menu Pool

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {z L : X → ℝ}
    {F : ℝ → X → Ω → X} {n k : ℕ} {q : ℝ} {S : Set X}

private theorem increment_slot (hL : Measurable L)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2)) (hq1 : q ≤ 1)
    (hd : ∀ v x, v ∈ S → ¬0 < L v → z x ≤ z v →
      q ≤ ∫ y, if 0 < L y then (1:ℝ) else 0 ∂μ.map (F (z v) x))
    (p : Past X n k) (hp : ∀ i, p.2 i ∈ S) (o : OrderCode n) (j : Fin (n+1)) :
    potential z L p + (if done z L p then 0 else q) ≤
      ∫ u, nextPotential z L F p (o,j,u) ∂μ := by
  by_cases h : done z L p
  · simp [potential,nextPotential,h]
  let v := victimRank z p.2 o
  by_cases hv : 0 < L (p.2 v)
  · have hv' : 0 < L (p.2 (victimRank z p.2 o)) := hv
    simpa [potential,nextPotential,h,hv'] using add_le_add (charge_le L p.2) hq1
  let a := cut z p.2 o
  let x := p.2 (v.succAbove j)
  let g (y : X) := if 0 < L y then (1:ℝ) else 0
  have hg : Measurable g := Measurable.ite (measurableSet_lt measurable_const hL)
    measurable_const measurable_const
  have hf : Measurable (F a x) :=
    hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hi : Integrable (fun u => g (F a x u)) μ :=
    .of_bound (hg.comp hf).aestronglyMeasurable 1 (ae_of_all _ fun u => by
      unfold g; split <;> simp)
  have he (u : Ω) : nextPotential z L F p (o,j,u) = charge L p.2 + g (F a x u) := by
    rw [nextPotential, ite_eq_right (not_or.mpr ⟨h,hv⟩)]
    exact charge_update L p.2 v (F a x u) hv
  have hl : q ≤ ∫ y, g y ∂μ.map (F a x) := hd (p.2 v) x (hp v) hv (le_cut z p.2 o _)
  rw [integral_map hf.aemeasurable hg.aestronglyMeasurable] at hl
  simp_rw [he]
  rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul,
    potential, ite_eq_right h, ite_eq_right h]
  exact add_le_add le_rfl hl

private theorem average_lower {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {ρ : Measure A} [IsProbabilityMeasure ρ] {ν : Measure B} [IsProbabilityMeasure ν]
    {f : A × B → ℝ} (hi : Integrable f (ρ.prod ν)) {r : ℝ}
    (hl : ∀ u, r ≤ ∫ v, f (u,v) ∂ν) : r ≤ ∫ e, f e ∂ρ.prod ν := by
  rw [integral_prod _ hi]
  simpa using integral_mono (integrable_const r) hi.integral_prod_left hl

theorem increment (hz : Measurable z) (hL : Measurable L)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2)) (hq1 : q ≤ 1)
    (hd : ∀ v x, v ∈ S → ¬0 < L v → z x ≤ z v →
      q ≤ ∫ y, if 0 < L y then (1:ℝ) else 0 ∂μ.map (F (z v) x))
    (p : Past X n k) (hp : ∀ i, p.2 i ∈ S) :
    potential z L p + (if done z L p then 0 else q) ≤
      ∫ e, nextPotential z L F p e ∂directEventLaw μ n := by
  have hm : Measurable (nextPotential z L F p) :=
    (measurable_nextPotential hz hL hF n k).of_uncurry_left
  have hb (e : DirectEvent Ω n) : ‖nextPotential z L F p e‖ ≤ population n + 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (nextPotential_nonneg _ _ _ _ _)]
    exact nextPotential_le _ _ _ _ _
  unfold directEventLaw
  refine average_lower (.of_bound hm.aestronglyMeasurable _ (ae_of_all _ hb)) fun o => ?_
  refine average_lower (.of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable _
    (ae_of_all _ fun e => hb (o,e))) ?_
  exact increment_slot μ hL hF hq1 hd p hp o

end ParticleReview.Slice
