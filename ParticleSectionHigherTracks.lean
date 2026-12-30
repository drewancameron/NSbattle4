module

public import ParticleSectionPool
public import ParticleSectionEndpoint
import all ParticleSharedReadout

/-! # Stopped event agreement at a prescribed population power -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Shared.Draws
open Pool Location

variable {X W U V : Type} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace U] [MeasurableSpace V]
    {D : Kernel X W} {Q : Kernel W X}
    {ρ : Measure U} [IsProbabilityMeasure ρ] {ν : Measure V} [IsProbabilityMeasure ν]
    {z L : X → ℝ} {π : Measure X} [IsProbabilityMeasure π]
    {δ : ℝ} {m : ℕ → ℕ} {H : ℝ}

attribute [local irreducible] Pool.pickIndex Pool.pick

variable (S : Draws D Q z ρ ν)

/-- One error bound per row, chosen before the stopped event. -/
def TracksOrder (d : ℕ) (π : Measure X) (m : ℕ → ℕ) (L : X → ℝ) (δ : ℝ) : Prop :=
  ∃ E : ℕ → ℝ, Tendsto (fun n => population n ^ d * E n) atTop (𝓝 0) ∧
    ∀ n (A : Set (History X n)), MeasurableSet A →
      (∀ P Q i, 1 ≤ i → History.gap z L δ n i P < 0 → Slice.Through P Q i →
        (P ∈ A ↔ Q ∈ A)) →
      |(directLaw π (ρ.prod unitDraw) n).real
          (directHistory z (exactDraw S.d S.G) n ⁻¹' A) -
        (directLaw π (ρ.prod (blockLaw ν (m n))) n).real
          (directHistory z (auxiliary (m n) z S.d S.g) n ⁻¹' A)| ≤ E n

open Growing

variable [MeasurableEq X] [∀ w, NullSingletonClass ((Q w).map z)]
    [IsMarkovKernel D] [IsMarkovKernel Q] {η : Measure W} [IsProbabilityMeasure η]

/-- Agreement at order d for one explicit growth condition at the horizon H + 1.
The same bound covers every measurable event determined through a strict hit. -/
theorem tracks_order (d : ℕ)
    (R : SectionRun π (ρ.prod unitDraw) η D Q z (exactDraw S.d S.G))
    (stop : SectionStop π (ρ.prod unitDraw) z (exactDraw S.d S.G) L δ H)
    (hm : ∀ᶠ n in atTop, population n ^ (d+1) *
      Real.exp (slowConstant d (H+1) * slowRoot n) ≤ (m n : ℝ) + 1) :
    S.TracksOrder d π m L δ := by
  let T := H + 1
  have ht : H < T := lt_add_one _
  let P n := directLaw π (jointLaw ρ ν (m n)) n
  let M n := directHistory z (S.reference (m n)) n ⁻¹' Slice.missed z L δ T n
  let A n := {ζ | ¬ Slice.Through (directHistory z (S.reference (m n)) n ζ)
    (directHistory z (S.finite (m n)) n ζ) (NestedSampling.completed n T)}
  have hr : Tendsto (fun n => population n ^ d * (P n).real (M n)) atTop (𝓝 0) :=
    (stop.miss ht d).congr fun n => congrArg (population n ^ d * ·)
      (congrArg ENNReal.toReal ((S.exact_history π n (m n)).measure_mem_eq
        (Slice.measurableSet_missed S.rank stop.score δ T n)))
  have ha : Tendsto (fun n => population n ^ d * (P n).real (A n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => mul_nonneg (by unfold population; positivity) measureReal_nonneg)
      (fun n => mul_le_mul_of_nonneg_left
        (S.bound R.joint (slow_conjugate n) n (m n) (NestedSampling.completed n T))
        (by unfold population; positivity))
      (slow_rate_explicit d (stop.stop.positive.trans ht).le hm)
  refine ⟨fun n => (P n).real (M n) + (P n).real (A n),?_,?_⟩
  · simpa only [mul_add,add_zero] using hr.add ha
  intro n B hB h
  rw [measureReal_def,measureReal_def,(S.exact_history π n (m n)).measure_mem_eq hB,
    ← (S.pool_history π n (m n)).measure_mem_eq hB]
  refine le_trans (event_gap (P n) (M := M n ∪ A n) ?_) (measureReal_union_le _ _)
  intro ζ hζ
  have h1 : directHistory z (S.reference (m n)) n ζ ∉ Slice.missed z L δ T n :=
    fun e => hζ (.inl e)
  obtain ⟨k,hk,hl,hg⟩ := not_not.mp h1
  have h2 : Slice.Through (directHistory z (S.reference (m n)) n ζ)
      (directHistory z (S.finite (m n)) n ζ) (NestedSampling.completed n T) :=
    by_contra fun e => hζ (.inr e)
  exact h _ _ k hk hg (h2.mono hl)

end ParticleReview.Shared.Draws
