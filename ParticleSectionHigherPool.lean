module

public import ParticleSectionHigherCompare
public import ParticleSectionHigherLaw
public import ParticleSectionHigherProduct
public import ParticleSectionHigherSize

/-! # Mixed moments for growing shared pools

The product of k scaled reports costs at most Nᵈ times a constant
when k ≤ 2d. The stopped event comparison uses this same d. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Shared.Draws
open Pool Location Growing

variable {X W U V : Type} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace U] [MeasurableSpace V]
    {D : Kernel X W} {Q : Kernel W X}
    {ρ : Measure U} [IsProbabilityMeasure ρ] {ν : Measure V} [IsProbabilityMeasure ν]
    {π : Measure X} [IsProbabilityMeasure π]
    {z L : X → ℝ} {δ H : ℝ} {d p k : ℕ} {m : ℕ → ℕ} {S : Draws D Q z ρ ν}

attribute [local irreducible] Pool.pickIndex Pool.pick

/-- One product on the pool row, with its actual implementation and
the same limiting Gaussian integral as in the exact sampler. -/
def PoolMixedMoment (S : Draws D Q z ρ ν) (π : Measure X) [IsProbabilityMeasure π]
    (m : ℕ → ℕ) (L : X → ℝ) (q : Fin p → SectionCoordinate X) (j : Fin k → Fin p)
    (J : ∀ n, History X n → ℕ) (M : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  let Y := fun n ζ => sectionProduct π z L q j J n
    (directHistory z (auxiliary (m n) z S.d S.g) n ζ)
  let P := fun n => directLaw π (ρ.prod (blockLaw ν (m n))) n
  let G := multivariateGaussian 0 M
  (∀ n, Integrable (Y n) (P n)) ∧ Integrable (fun x => ∏ a, x (j a)) G ∧
    Tendsto (fun n => ∫ ζ, Y n ζ ∂P n) atTop (𝓝 (∫ x, ∏ a, x (j a) ∂G))

variable {η : Measure W} [IsProbabilityMeasure η] [IsMarkovKernel D] [IsMarkovKernel Q]

/-- A single comparison covers every product through degree 2d,
with either strict search and arbitrary repetitions. -/
theorem TracksOrder.mixed_reports (ht : S.TracksOrder d π m L δ)
    (run : SectionRun π (ρ.prod unitDraw) η D Q z (exactDraw S.d S.G))
    (stop : SectionStop π (ρ.prod unitDraw) z (exactDraw S.d S.G) L δ H)
    (h0 : ∀ x, 0 ≤ L x) (q : Fin p → SectionCoordinate X)
    (j : Fin k → Fin p) (hk : k ≤ 2*d) :
    let M := sectionJointMatrix π D Q z L q H
    S.PoolMixedMoment π m L q j (History.index z L δ) M ∧
    ∀ b : ℕ → ℝ, (∃ t > H, ∀ᶠ n in atTop, t ≤ b n) →
      S.PoolMixedMoment π m L q j (fun n => History.deadline z L δ (b n) n) M := by
  let M := sectionJointMatrix π D Q z L q H
  let R n := directHistory z (exactDraw S.d S.G) n
  have key (J : ∀ n, History X n → ℕ) (hm : ∀ n, Measurable (J n))
      (hh : ∀ n (P Q : History X n) i, 1 ≤ i → History.gap z L δ n i P < 0 →
        Slice.Through P Q i → J n P = J n Q ∧ J n P ≤ i)
      (h : SectionMixedMoments π (ρ.prod unitDraw)
        (fun n ζ i => (q i).value π z L (J n (R n ζ)) (R n ζ)) M) :
      S.PoolMixedMoment π m L q j J M := by
    obtain ⟨_,hi,he⟩ := h j
    have hp (n) (P Q : History X n) (i) (h1 : 1 ≤ i) (hg : History.gap z L δ n i P < 0)
        (hPQ : Slice.Through P Q i) :
        sectionProduct π z L q j J n P = sectionProduct π z L q j J n Q := by
      obtain ⟨h₁,h₂⟩ := hh n P Q i h1 hg hPQ
      exact sectionProduct_through π z L q j hPQ h₁ h₂
    obtain ⟨hY,hlim⟩ := ht.expectation (sectionProduct π z L q j J)
      (measurable_sectionProduct π S.rank stop.score q j hm)
      (sectionProduct_bound π z h0 q j J hk) hp he
    exact ⟨hY,hi,hlim⟩
  obtain ⟨hi,hb⟩ := stop.mixed_reports run h0 q
  exact ⟨key _ (History.measurable_index S.rank stop.score δ)
    (fun _ _ _ _ hk hg hPQ => hPQ.index hk hg) hi,
    fun b hc => key _ (fun n => History.measurable_deadline S.rank stop.score δ (b n) n)
      (fun n _ _ _ hk hg hPQ => hPQ.deadline hk hg (b n)) (hb b hc)⟩

variable [MeasurableEq X] [∀ w, NullSingletonClass ((Q w).map z)]
    (S)

/-- A single pool sequence dominating every population power works
for every fixed finite product, with no order supplied to the sampler. -/
theorem mixed_superpower
    (run : SectionRun π (ρ.prod unitDraw) η D Q z (exactDraw S.d S.G))
    (stop : SectionStop π (ρ.prod unitDraw) z (exactDraw S.d S.G) L δ H)
    (hm : ∀ l : ℕ, ∀ᶠ n in atTop, population n ^ l ≤ (m n : ℝ) + 1)
    (h0 : ∀ x, 0 ≤ L x) (q : Fin p → SectionCoordinate X) (j : Fin k → Fin p) :
    let M := sectionJointMatrix π D Q z L q H
    S.PoolMixedMoment π m L q j (History.index z L δ) M ∧
    ∀ b : ℕ → ℝ, (∃ t > H, ∀ᶠ n in atTop, t ≤ b n) →
      S.PoolMixedMoment π m L q j (fun n => History.deadline z L δ (b n) n) M :=
  (S.tracks_order k run stop (orderPool_of_superpower hm k _)).mixed_reports run stop h0 q j
    (by omega)

end ParticleReview.Shared.Draws
