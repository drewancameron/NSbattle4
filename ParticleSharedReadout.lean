module

public import ParticleSharedBound

/-! # Marginal event probabilities on the stopped labelled path

For one error sequence the comparison holds simultaneously for all
measurable events determined by the history through the first strict hit.
Events can change with the population. The exact and finite probabilities
refer to the two original simulators on their own event spaces. -/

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
    {δ : ℝ} {m : ℕ → ℕ} {moments : Bool}

attribute [local irreducible] Pool.pickIndex Pool.pick

private theorem event_gap {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B M : Set Ω}
    (h : ∀ ζ, ζ ∉ M → (ζ ∈ A ↔ ζ ∈ B)) :
    |μ.real A - μ.real B| ≤ μ.real M := by
  have bound (C E : Set Ω) (he : ∀ ζ, ζ ∉ M → ζ ∈ C → ζ ∈ E) :
      μ.real C - μ.real E ≤ μ.real M := by
    rw [sub_le_iff_le_add']
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro ζ hζ
    by_cases hm : ζ ∈ M
    · exact Or.inr hm
    · exact Or.inl (he ζ hm hζ)
  exact abs_sub_le_iff.mpr
    ⟨bound A B (fun ζ hm => (h ζ hm).mp),bound B A (fun ζ hm => (h ζ hm).mpr)⟩

variable (S : Draws D Q z ρ ν)

/-- One error bound per row, chosen before the stopped event. -/
def Tracks (moments : Bool) (π : Measure X) (m : ℕ → ℕ) (L : X → ℝ) (δ : ℝ) : Prop :=
  ∃ E : ℕ → ℝ, Tendsto (fun n => (if moments then population n else 1) * E n) atTop (𝓝 0) ∧
    ∀ n (A : Set (History X n)), MeasurableSet A →
      (∀ P Q i, 1 ≤ i → History.gap z L δ n i P < 0 → Slice.Through P Q i →
        (P ∈ A ↔ Q ∈ A)) →
      |(directLaw π (ρ.prod unitDraw) n).real
          (directHistory z (exactDraw S.d S.G) n ⁻¹' A) -
        (directLaw π (ρ.prod (blockLaw ν (m n))) n).real
          (directHistory z (auxiliary (m n) z S.d S.g) n ⁻¹' A)| ≤ E n

theorem tracks (ha : Growing.Agree moments π (fun n => jointLaw ρ ν (m n)) z
    (fun n => S.reference (m n)) (fun n => S.finite (m n)) L δ) :
    S.Tracks moments π m L δ := by
  obtain ⟨M,hr,he⟩ := ha
  refine ⟨fun n => (directLaw π (jointLaw ρ ν (m n)) n).real (M n),?_,?_⟩
  · cases moments <;> simpa using hr
  intro n A hA h
  rw [measureReal_def,measureReal_def,(S.exact_history π n (m n)).measure_mem_eq hA,
    ← (S.pool_history π n (m n)).measure_mem_eq hA]
  refine event_gap (directLaw π (jointLaw ρ ν (m n)) n) ?_
  intro ζ hζ
  obtain ⟨k,hk,hg,hp⟩ := he n ζ hζ
  exact h _ _ k hk hg hp

variable {S}
omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π]

/-- A readout may comprise the stopping index and any collection of marks.
Measurability is required only at deterministic indices. -/
theorem Tracks.readout {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)]
    (h : S.Tracks moments π m L δ) (hL : Measurable L) :
    ∃ E : ℕ → ℝ, Tendsto (fun n => (if moments then population n else 1) * E n) atTop (𝓝 0) ∧
      ∀ n (R : ℕ → History X n → Y n), (∀ i, Measurable (R i)) →
        (∀ i P Q, Slice.Through P Q i → R i P = R i Q) →
        ∀ A : Set (Y n), MeasurableSet A →
          let T := fun P => R (History.index z L δ n P) P
          |(directLaw π (ρ.prod unitDraw) n).real
              (directHistory z (exactDraw S.d S.G) n ⁻¹' (T ⁻¹' A)) -
            (directLaw π (ρ.prod (blockLaw ν (m n))) n).real
              (directHistory z (auxiliary (m n) z S.d S.g) n ⁻¹' (T ⁻¹' A))| ≤ E n := by
  obtain ⟨E,hr,h⟩ := h
  refine ⟨E,hr,?_⟩
  intro n R hR hp A hA T
  have hm : Measurable (Function.uncurry R) := measurable_from_prod_countable_right hR
  have ht : Measurable T :=
    hm.comp ((History.measurable_index S.rank hL δ n).prodMk measurable_id)
  apply h n _ (ht hA)
  intro P Q k hk hg hg'
  obtain ⟨he,hle⟩ := hg'.index hk hg
  have eq : T P = T Q := by
    unfold T
    rw [← he]
    exact hp _ P Q (hg'.mono hle)
  exact iff_of_eq (congrArg (· ∈ A) eq)

end ParticleReview.Shared.Draws
