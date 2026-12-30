module

public import ParticleSharedPath
public import ParticleSharedRate
public import ParticleSectionMaxHistory
public import ParticleGrowingBridge

/-! # A population-uniform comparison without a section-mass floor -/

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

variable {η : Measure W} [IsProbabilityMeasure η] {p q H : ℝ}
    {moments : Bool} {m : ℕ → ℕ} [∀ w, NullSingletonClass ((Q w).map z)]

omit [∀ w, NullSingletonClass ((Q w).map z)] in
private theorem parent_bound (π : Measure X) [IsProbabilityMeasure π] (n m l : ℕ) :
    S.failure π n m l ≤
      historyCost ((directLaw π (ρ.prod unitDraw) n).map (directHistory z (exactDraw S.d S.G) n))
        z (fun s => budget D Q m z s.2) l := by
  have hr := S.failure_le π n m l
  refine hr.trans (Finset.sum_le_sum fun k _ => ?_)
  let φ := fun P : History X n => input z (P k).1 (P k).2.1 (P k).2.2
  have hφ : Measurable φ := (measurable_input S.rank n).comp (measurable_pi_apply k)
  have hb x := budget_mem D Q m S.rank x
  refine integral_mono_of_nonneg (ae_of_all _ fun P => (cost_mem D Q S.rank m (φ P)).1)
    (Integrable.of_bound ((measurable_budget D Q m S.rank).comp hφ.snd).aestronglyMeasurable 1
      (ae_of_all _ fun P => ?_)) (ae_of_all _ fun P => ?_)
  · change ‖budget D Q m z (φ P).2‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (hb _).1]
    exact (hb _).2
  · exact budget_dominates D Q m S.rank (Slice.le_cut z (P k).1 (P k).2.1
      ((Menu.victimRank z (P k).1 (P k).2.1).succAbove (P k).2.2))

/-- All record entries through l, including their deletion orders and parent
slots. The exponent p can be any real number strictly greater than one. -/
theorem bound (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q)
    (hp : p.HolderConjugate q) (n m l : ℕ) :
    S.failure π n m l ≤ (l : ℝ) * 2 * Real.exp (2*q*l/population n) *
      (((1+1/(p-1)) / ((m : ℝ) + 1)) ^ (1/p)) := by
  have ha (x : X) : ∀ᵐ w ∂D x, Q w {y | z y = z x} = 0 := by
    refine ae_of_all _ fun w => ?_
    change Q w (z ⁻¹' {z x}) = 0
    rw [← Measure.map_apply S.rank (measurableSet_singleton _),measure_singleton]
  have hb x := budget_mem D Q m S.rank x
  have hl := historyCost_maxStep π (ρ.prod unitDraw) h hp S.rank ha
    (measurable_exactDraw S.md S.mG)
    (fun a x _ _ hf bf => exactDraw_law S.rank S.md S.aux S.mG S.redraw a x hf bf)
    n l (measurable_budget D Q m S.rank) (fun x => (hb x).1)
    (B := 1) (fun x => by rw [abs_of_nonneg (hb x).1]; exact (hb x).2)
  refine ((S.parent_bound π n m l).trans hl).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ (budget_lp m h hp.lt S.rank)
      (one_div_nonneg.mpr hp.pos.le)) (by positivity))
  exact integral_nonneg fun x => Real.rpow_nonneg (hb x).1 _

theorem horizon (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q)
    (hp : p.HolderConjugate q) (hH : 0 ≤ H) (hm : Shared.Fast p moments m) :
    Tendsto (fun n => population n ^ moments.toNat * S.failure π n (m n) (completed n H))
      atTop (𝓝 0) :=
  squeeze_zero (fun _ => mul_nonneg (by unfold population; positivity) measureReal_nonneg)
    (fun n => mul_le_mul_of_nonneg_left (S.bound h hp n (m n) (completed n H))
      (by unfold population; positivity)) (rate_zero hp hH hm)


theorem agreement (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q)
    (hp : p.HolderConjugate q) (hm : Shared.Fast p moments m)
    (hL : Measurable L) {δ : ℝ} (hH : 0 ≤ H)
    (miss : Slice.Small π (ρ.prod unitDraw) z (exactDraw S.d S.G) (Slice.missed z L δ H)) :
    Agree moments π (fun n => jointLaw ρ ν (m n)) z
      (fun n => S.reference (m n)) (fun n => S.finite (m n)) L δ :=
  agree_of_horizon (μ := fun n => jointLaw ρ ν (m n))
    (F := fun n => S.reference (m n)) (G := fun n => S.finite (m n))
    S.rank hL (fun n => S.exact_history π n (m n)) miss (S.horizon h hp hH hm)

/-- Transfer any proved exact-section inference to the implemented shared
pool array. The joint law must disintegrate in both directions, with atomless
conditional ranks. For d = 0 or 1, assume N^(p*(d+1))/(m+1) → 0 at some
p > 1. Section masses may be arbitrarily small on compact bands. -/
theorem comparison (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q)
    (hp : p.HolderConjugate q) (hm : Shared.Fast p moments m)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hj : Slice.Inference π (ρ.prod unitDraw) z (exactDraw S.d S.G) L) :
    Comparison moments π (ρ.prod unitDraw) (fun n => ρ.prod (blockLaw ν (m n)))
      z L (exactDraw S.d S.G) (fun n => auxiliary (m n) z S.d S.g) := by
  intro δ hδ
  refine compare_of_agree (μ := fun n => jointLaw ρ ν (m n))
    (ν := fun n => ρ.prod (blockLaw ν (m n))) (F := fun n => S.reference (m n))
    (G := fun n => S.finite (m n)) (P := fun n => auxiliary (m n) z S.d S.g)
    S.rank hL h0 hj (fun n => S.measurable_reference (m n)) (fun n => S.measurable_finite (m n))
    (fun n => measurable_auxiliary (m n) S.rank S.md S.mg)
    (fun n => S.exact_history π n (m n)) (fun n => S.pool_history π n (m n)) ?_ hδ
  intro b hb
  obtain ⟨t,stop,rest⟩ := hj.comparison hb
  exact S.agreement h hp hm hL (stop.positive.trans (lt_add_one t)).le (rest (lt_add_one t)).1

end Draws
end ParticleReview.Shared
