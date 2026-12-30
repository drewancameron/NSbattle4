module

public import ParticleSharedCharge
public import ParticleSharedCoupling
public import ParticleGrowingUncapped

/-! # A finite-history comparison for arbitrary random sections -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Shared
open Pool Growing Location

variable {X W U V : Type} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace U] [MeasurableSpace V]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {ρ : Measure U} [IsProbabilityMeasure ρ] {ν : Measure V} [IsProbabilityMeasure ν]
    {z L : X → ℝ} {π : Measure X} [IsProbabilityMeasure π]

attribute [local irreducible] Pool.pickIndex Pool.pick

namespace Draws

variable [MeasurableEq X] (S : Draws D Q z ρ ν)

omit [IsMarkovKernel D] in
/-- At a null section the coupling keeps the seed almost surely. -/
theorem step_bound (m : ℕ) (a : ℝ) (x : X) :
    (jointLaw ρ ν m).real {e | S.reference m a x e ≠ S.finite m a x e} ≤
      cost D Q m z (a,x) := by
  let T := {e | S.reference m a x e ≠ S.finite m a x e}
  have hR : Measurable (S.reference m a x) := (S.measurable_reference m).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hF : Measurable (S.finite m a x) := (S.measurable_finite m).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hT : MeasurableSet T := (measurableSet_eq_fun hR hF).compl
  let f w := charge m (mass (Q w) z a)
  have hf : Measurable f := (measurable_charge m).comp ((measurable_mass Q S.rank).comp
    (measurable_id.prodMk measurable_const))
  have hd : Measurable (S.d x) := S.md.of_uncurry_left
  have hi : Integrable (f ∘ S.d x) ρ := by
    apply Integrable.of_bound (hf.comp hd).aestronglyMeasurable 1
    apply ae_of_all
    intro u
    have hb : mass (Q (S.d x u)) z a ∈ Set.Icc (0:ℝ) 1 := by
      rw [mass_eq _ S.rank]
      exact ⟨measureReal_nonneg,measureReal_le_one⟩
    rw [Function.comp_apply,Real.norm_eq_abs]
    unfold f
    rw [abs_of_nonneg (charge_mem m hb).1]
    exact (charge_mem m hb).2
  have hj : Integrable (T.indicator (1 : jointNoise U V m → ℝ)) (jointLaw ρ ν m) :=
    (integrable_const _).indicator hT
  change (jointLaw ρ ν m).real T ≤ ∫ w, f w ∂D x
  rw [← S.aux x, integral_map hd.aemeasurable hf.aestronglyMeasurable,
    ← integral_indicator_one hT,integral_prod _ hj]
  refine integral_mono hj.integral_prod_left hi fun u => ?_
  let w := S.d x u
  have h := charge_le (G := S.G w) (g := S.g w) m S.rank S.mg.of_uncurry_left (S.point w)
    (measurable_draw S.mG w a x) (S.redraw w a x)
  change (indexLaw ν m).real (Prod.mk u ⁻¹' T) ≤ _ at h
  rw [← integral_indicator_one (hT.preimage measurable_prodMk_left)] at h
  exact h


theorem failure_le (π : Measure X) [IsProbabilityMeasure π] (n m l : ℕ) :
    S.failure π n m l ≤
      historyCost ((directLaw π (ρ.prod unitDraw) n).map (directHistory z (exactDraw S.d S.G) n))
        z (cost D Q m z) l :=
  disagreement_cost_of_identical π (jointLaw ρ ν m) S.rank (S.measurable_reference m)
    (S.measurable_finite m) n l (measurable_cost D Q S.rank m) (cost_mem D Q S.rank m)
    (S.step_bound m) (S.exact_history π n m).symm

/-- For every prior and fixed row, the entire labelled history on any
finite prefix agrees with probability tending to one as the pool grows. -/
theorem prefix_limit (π : Measure X) [IsProbabilityMeasure π] (n l : ℕ) :
    Tendsto (fun m => S.failure π n m l) atTop (𝓝 0) :=
  squeeze_zero (fun _ => measureReal_nonneg) (fun m => S.failure_le π n m l)
    (historyCost_tendsto _ S.rank l (p := fun m => cost D Q m z)
      (measurable_cost D Q S.rank) (cost_mem D Q S.rank) (cost_tendsto D Q S.rank))

theorem first_hit (hL : Measurable L)
    (hits : ∀ n, ∀ᵐ ζ ∂directLaw π (ρ.prod unitDraw) n, ∀ δ : ℝ, 0 < δ →
      directIndex z (exactDraw S.d S.G) L δ n ζ ≠ 0) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m => (directLaw π (jointLaw ρ ν m) n).real
      (failedHit z L δ (S.reference m) (S.finite m) n)) atTop (𝓝 0) :=
  uncapped_limit (μ := jointLaw ρ ν) (F := S.reference) (G := S.finite)
    S.rank hL hits (S.exact_history π) (S.prefix_limit π) n hδ

/-- The threshold can depend on the row, tolerance floor and error budget.
No conditional atomlessness or positive section floor is required. -/
theorem simultaneous (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hits : ∀ n, ∀ᵐ ζ ∂directLaw π (ρ.prod unitDraw) n, ∀ δ : ℝ, 0 < δ →
      directIndex z (exactDraw S.d S.G) L δ n ζ ≠ 0)
    {δ ε : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hε : ∀ n, 0 < ε n) :
    ∃ M : ℕ → ℕ, ∀ n m, M n ≤ m →
      (directLaw π (jointLaw ρ ν m) n).real
        {ζ | ∃ b ≥ δ n, ζ ∈ failedHit z L b (S.reference m) (S.finite m) n} ≤ ε n :=
  uncapped_simultaneous (μ := jointLaw ρ ν) (F := S.reference) (G := S.finite)
    S.rank hL hits (S.exact_history π) (S.prefix_limit π) h0 hδ hε

end Draws
end ParticleReview.Shared
