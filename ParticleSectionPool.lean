module

public import ParticleSectionReports
public import ParticleSectionTransfer

/-! # Consistency rates for stopped reports from growing shared pools -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Shared.Draws
open Pool Location

variable {X W U V : Type} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace U] [MeasurableSpace V]
    {D : Kernel X W} {Q : Kernel W X}
    {ρ : Measure U} [IsProbabilityMeasure ρ] {ν : Measure V}
    {π : Measure X} [IsProbabilityMeasure π] {z L u : X → ℝ}
    {δ t : ℝ} {moments : Bool} {m : ℕ → ℕ}

attribute [local irreducible] Pool.pickIndex Pool.pick

/-- The error probability multiplied by N^moments.toNat tends to zero. -/
def PoolSmall (S : Draws D Q z ρ ν) (moments : Bool) (π : Measure X) (m : ℕ → ℕ)
    (E : ∀ n, Set (History X n)) : Prop :=
  Tendsto (fun n => population n ^ moments.toNat *
    (directLaw π (ρ.prod (blockLaw ν (m n))) n).real
      (directHistory z (auxiliary (m n) z S.d S.g) n ⁻¹' E n)) atTop (𝓝 0)

variable {S : Draws D Q z ρ ν}

/-- Transfer a measurable event determined by the history up to the first
strict hit. On streams without a hit there is no restriction on the event. -/
theorem Tracks.poolSmall (ht : S.Tracks moments π m L δ) {E : ∀ n, Set (History X n)}
    (he : Slice.Small π (ρ.prod unitDraw) z (exactDraw S.d S.G) E)
    (hmeas : ∀ n, MeasurableSet (E n))
    (hthrough : ∀ n (P Q : History X n) i, 1 ≤ i → History.gap z L δ n i P < 0 →
      Slice.Through P Q i → (P ∈ E n ↔ Q ∈ E n)) :
    S.PoolSmall moments π m E := by
  obtain ⟨B,hB,h⟩ := ht
  have hb : Tendsto (fun n => population n ^ moments.toNat * B n) atTop (𝓝 0) := by
    cases moments <;> simpa using hB
  have lim := (he moments.toNat).add hb
  rw [zero_add] at lim
  refine squeeze_zero (fun n => mul_nonneg (by unfold population; positivity)
    measureReal_nonneg) (fun n => ?_) lim
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by
    linarith [(abs_le.mp (h n (E n) (hmeas n) (hthrough n))).1]) (by unfold population; positivity)

/-- One error event for the total and posterior, for the first hit and
also each finite deadline eventually past the crossing by a fixed margin. -/
theorem Tracks.reports (ht : S.Tracks moments π m L δ)
    (h : Growing.SectionTotals π (ρ.prod unitDraw) z (exactDraw S.d S.G))
    (hL : Measurable L) (bL : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hp : 0 < ∫ x, L x ∂π) (htpos : 0 < t)
    (hm : ∀ {H}, t < H → Slice.Small π (ρ.prod unitDraw) z (exactDraw S.d S.G)
      (Slice.missed z L δ H))
    (hu : Measurable u) (bu : ∃ U : ℝ, ∀ x, |u x| ≤ U) {ε : ℝ} (hε : 0 < ε) :
    let R := fun J : ∀ n, History X n → ℕ =>
      S.PoolSmall moments π m (fun n => {P |
        ε ≤ |History.total z u n (J n P) P - ∫ x, u x ∂π| ∨
        ε ≤ |History.posterior z L u n (J n P) P -
          (∫ x, L x * u x ∂π) / (∫ x, L x ∂π)|})
    R (History.index z L δ) ∧
    ∀ b : ℕ → ℝ, (∃ c > t, ∀ᶠ n in atTop, c ≤ b n) →
      R (fun n => History.deadline z L δ (b n) n) := by
  let E (J : ∀ n, History X n → ℕ) (n : ℕ) := {P |
    ε ≤ |History.total z u n (J n P) P - ∫ x, u x ∂π| ∨
    ε ≤ |History.posterior z L u n (J n P) P - (∫ x, L x * u x ∂π) / (∫ x, L x ∂π)|}
  have key (J : ∀ n, History X n → ℕ) (hj : ∀ n, Measurable (J n))
      (hh : ∀ n (P Q : History X n) i, 1 ≤ i → History.gap z L δ n i P < 0 →
        Slice.Through P Q i → J n P = J n Q ∧ J n P ≤ i)
      (he : Slice.Small π (ρ.prod unitDraw) z (exactDraw S.d S.G) (E J)) :
      S.PoolSmall moments π m (E J) := by
    refine ht.poolSmall he (fun n => ?_) (fun n P Q i hi hg hPQ => ?_)
    · exact (measurableSet_le measurable_const (continuous_abs.measurable.comp ((History.measurable_total_index S.rank hu
        (hj n)).sub measurable_const))).union
        (measurableSet_le measurable_const (continuous_abs.measurable.comp ((History.measurable_posterior_index S.rank hL hu
          (hj n)).sub measurable_const)))
    · obtain ⟨eq,le⟩ := hh n P Q i hi hg hPQ
      simp only [E,Set.mem_ofPred_eq,← eq,(hPQ.mono le).total,(hPQ.mono le).posterior]
  obtain ⟨hi,hd⟩ := h.reports hL bL hp htpos hm hu bu hε
  exact ⟨key _ (History.measurable_index S.rank hL δ)
    (fun _ _ _ _ hk hg hPQ => hPQ.index hk hg) hi,
    fun b hb => key _ (fun n => History.measurable_deadline S.rank hL δ (b n) n)
      (fun n _ _ _ hk hg hPQ => hPQ.deadline hk hg (b n)) (hd b hb)⟩

end ParticleReview.Shared.Draws
