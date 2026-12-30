-- Public contracts for exact shared sections with no lower mass bound.
import ParticleExtensions

noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ProbabilityTheory
namespace SectionTargets
open ParticleReview.Pool ParticleReview.Shared ParticleReview.Location

attribute [local irreducible] Pool.pickIndex Pool.pick
variable {X W U V : Type} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace U] [MeasurableSpace V]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {ρ : Measure U} [IsProbabilityMeasure ρ] {ν : Measure V} [IsProbabilityMeasure ν]
    {π : Measure X} [IsProbabilityMeasure π] {η : Measure W} [IsProbabilityMeasure η]
    {z f L : X → ℝ} {a b u v H A δ ε : ℝ} {n j : ℕ}

-- Neither seed eligibility nor a positive section mass is needed here.
theorem nested (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (ha : a ≤ u) (hu : u ≤ v) (hv : v ≤ b) (x : X) :
    |sectionStep D Q z v f x - sectionStep D Q z u f x| ≤
      2 * sectionStep D Q z b (strip z a b) x :=
  sectionStep_strip_le D Q hz hf hb ha hu hv x

theorem cell (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q) (hz : Measurable z)
    (hu : π.map z = unitDraw) (i : Growing.SectionCell n) :
    (∫ x, Growing.sectionCellWeight D Q z i x ∂π) ≤ (1 / population n)^2 :=
  Growing.sectionCellWeight_integral h hz hu i

section Direct
open ParticleReview.Growing
variable {F : ℝ → X → V → X}

theorem source_tail (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × V => F t.1 t.2.1 t.2.2)) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (hu : 0 < u) (hu' : u ≤ 1) :
    (Pool.directLaw π ν n).real {ζ | b ≤ |source π ν z F f j ζ|} ≤
      2 * Real.exp ((population n + j) * u^2 - u*b) :=
  Growing.source_tail π ν hz hF n j hf hb hu hu' b

theorem mesh (h : SectionRun π ν η D Q z F) (t : ℝ) :
    (Pool.directLaw π ν n).real {ζ | ∃ k ≤ j, ¬ MeshGood D Q z (Slice.past z F k ζ)
      (sectionBudget n j t)} ≤ 2 * Real.exp (-t) :=
  mesh_confidence ν h.joint h.rank h.uniform h.draw h.bound n j t

theorem random_cut (h : SectionRun π ν η D Q z F)
    {ζ : Pool.DirectNoise X V n} (ho : PastOrdered z (Slice.past z F j ζ))
    (hg : MeshGood D Q z (Slice.past z F j ζ) b) (o : OrderCode n)
    (ha : cut z (Slice.past z F j ζ).2 o ∈ Icc (0:ℝ) 1) :
    ∃ i : SectionCell n, ∀ g : X → ℝ, Measurable g → (∀ x, |g x| ≤ 1) →
      |population n * directPrediction ν z F g (Slice.past z F j ζ).2 -
        recordSum z (maskedStep D Q z (leftEdge i) g) (Slice.past z F j ζ)| ≤ 1 + 5*b := by
  obtain ⟨i,hi⟩ := section_cell ha n
  exact ⟨i,fun _ hf hb => hg.predict ho h.rank h.draw h.law o hi hf hb⟩

theorem record (S : SectionRun π ν η D Q z F) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (hH : 0 ≤ H) (hA : 0 ≤ A) :
    (Pool.directLaw π ν n).real {ζ | ¬ RecordGood π z F f n H A ζ} ≤
      (2 + 4 * (H+1)^2) * population n ^ (-A) :=
  S.concentration hf hb hH hA n

theorem centers (S : SectionRun π ν η D Q z F) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (hH : 0 ≤ H) {ζ : Pool.DirectNoise X V n}
    (hg : RecordGood π z F f n H A ζ) (hj : j ≤ NestedSampling.completed n H) :
    |recordSum z f (Slice.past z F j ζ) / population n -
      sectionCenter π z (j / population n) f| ≤
        recordRadius n H A / population n + 2*(H+1)*H / population n ∧
    ∀ o, |cut z (Slice.past z F j ζ).2 o - Real.exp (-(j:ℝ) / population n)| ≤
        (3 * recordRadius n H A + 1 + H) / population n :=
  ⟨hg.centered S.rank S.uniform hf hb hH hj,hg.cutoff hH hj⟩

theorem rates (hH : 0 ≤ H) (A : ℝ) :
    Tendsto (fun n => sectionBudget n (NestedSampling.completed n H) (A * Real.log (population n)) /
      Real.sqrt (population n)) atTop (𝓝 0) ∧
    Tendsto (fun n => recordRadius n H A / population n) atTop (𝓝 0) ∧
    Tendsto (fun n => (3 * recordRadius n H A + 1 + H) / population n) atTop (𝓝 0) :=
  ⟨sectionBudget_small hH A,recordRadius_small hH A,cutoff_small hH A⟩

theorem simultaneous (S : SectionRun π ν η D Q z F) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (hH : 0 ≤ H) (hA : 0 ≤ A) :
    (Pool.directLaw π ν n).real {ζ | ¬ PathGood π z F f n H A ζ} ≤
      (2 * H + 3) * (2 + 4 * (H+1)^2) * population n ^ (1-A) :=
  S.path hf hb hH hA n

theorem live_total (S : SectionRun π ν η D Q z F) (hb : ∀ x, |f x| ≤ 1)
    {ζ : Pool.DirectNoise X V n} (h : PathGood π z F f n H A ζ)
    (hj : j ≤ NestedSampling.completed n H) :
    let P := Pool.directHistory z F n ζ
    |History.liveMean f n j P - inflow π z n j f| ≤ 2 * recordRadius n H A / population n ∧
    |History.total z f n j P - ∫ x, f x ∂π| ≤
      2 * (recordRadius n H A / population n + 2 * recordRadius n H A / population n +
        1 / population n) :=
  ⟨h.live S.rank S.uniform hb hj,h.total S.rank S.uniform hb hj⟩

theorem fixed_accuracy (S : SectionRun π ν η D Q z F)
    (hf : Measurable f) (hb : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    (hH : 0 ≤ H) (hε : 0 < ε) (p : ℕ) :
    Tendsto (fun n => population n ^ p * (Pool.directLaw π ν n).real
      {ζ | ∃ i ≤ NestedSampling.completed n H, ε ≤
        |History.total z f n i (Pool.directHistory z F n ζ) - ∫ x, f x ∂π|}) atTop (𝓝 0) :=
  S.totals hf hb hH hε p

end Direct

section Sampler
variable [∀ w, NullSingletonClass ((Q w).map z)] (S : Draws D Q z ρ ν)
    (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q) (hu : π.map z = unitDraw)
include h hu
omit [IsProbabilityMeasure ν] in
theorem direct : Growing.SectionRun π (ρ.prod unitDraw) η D Q z (exactDraw S.d S.G) :=
  S.sectionRun h hu

variable [StandardBorelSpace X]
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (ha : 0 < a) (ha1 : a ≤ 1) (hs : ∀ᵐ x ∂π, 0 < L x ↔ z x < a) (hδ : 0 < δ)
include hL h0 hb ha ha1 hs hδ

omit [IsProbabilityMeasure ν] in
theorem exact_stop :
    ∃ t, Pool.DirectStop π (ρ.prod unitDraw) z (exactDraw S.d S.G) L δ t ∧
      (∀ H > t, Slice.Small π (ρ.prod unitDraw) z (exactDraw S.d S.G) (Slice.missed z L δ H)) ∧
      ∀ ε > 0, Slice.Small π (ρ.prod unitDraw) z (exactDraw S.d S.G)
        (fun n => {P | ε ≤ |(History.index z L δ n P : ℝ) / population n - t|}) := by
  obtain ⟨t,ht⟩ := (S.sectionRun h hu).stopped hL h0 hb ha ha1 hs hδ
  exact ⟨t,ht.stop,fun _ hH => ht.miss hH,fun _ he => ht.index he⟩

theorem both (moments : Bool) :
    let m := subpowerPool moments
    ∃ t, Growing.SectionStop π (ρ.prod unitDraw) z (exactDraw S.d S.G) L δ t ∧
      Growing.RowStop π (fun n => ρ.prod (blockLaw ν (m n))) z
        (fun n => auxiliary (m n) z S.d S.g) L δ t ∧ S.Tracks moments π m L δ :=
  S.section_laws h hu (subpower_lower moments) hL h0 hb ha ha1 hs hδ
end Sampler

section Physical
variable [StandardBorelSpace X]
    {D' : Kernel (X × ℝ) W} {Q' : Kernel W (X × ℝ)}
    [IsMarkovKernel D'] [IsMarkovKernel Q']
    [∀ w, NullSingletonClass ((Q' w).map (RandomRank.rank π L))]

theorem deadlines (S : Draws D' Q' (RandomRank.rank π L) ρ ν)
    (h : ((π.prod unitDraw) ⊗ₘ D').map Prod.swap = η ⊗ₘ Q')
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (ha : 0 < (π {x | 0 < L x}).toReal) (hδ : 0 < δ) :
    let r := RandomRank.rank π L
    let l := L ∘ Prod.fst
    ∃ t, Pool.DirectStop (π.prod unitDraw) (ρ.prod unitDraw) r (exactDraw S.d S.G) l δ t ∧
      ∀ b : ℕ → ℝ, (∃ c > t, ∀ᶠ n in atTop, c ≤ b n) →
      ∀ f : X → ℝ, Measurable f → (∃ U : ℝ, ∀ x, |f x| ≤ U) → ∀ ε > 0,
        let E := fun n => {P : History (X × ℝ) n |
          let j := History.deadline r l δ (b n) n P
          ε ≤ |History.total r (f ∘ Prod.fst) n j P - ∫ x, f x ∂π| ∨
          ε ≤ |History.posterior r l (f ∘ Prod.fst) n j P -
            (∫ x, L x * f x ∂π) / (∫ x, L x ∂π)|}
        Slice.Small (π.prod unitDraw) (ρ.prod unitDraw) r (exactDraw S.d S.G) E ∧
          S.PoolSmall true (π.prod unitDraw) (subpowerPool true) E := by
  obtain ⟨t,stop,_,reports⟩ := S.section_score h (subpower_lower true) hL h0 hb ha hδ
  exact ⟨t,stop.stop,fun b hB _ hf bf _ he => (reports hf bf he).2 b hB⟩
end Physical

section Example
open Shared.Square
open Pool.Square (rank)

theorem at_one : Pool.DirectStop prior (unitDraw.prod unitDraw) rank
    (exactDraw draw implementation.G) halfScore 1 (Real.log 4) := by
  rw [← plateau_one.1]
  exact (stopped_sections one_pos).stop

theorem exact_quarter (hε : 0 < ε) :
    Slice.Small prior (unitDraw.prod unitDraw) rank (exactDraw draw implementation.G)
      (fun n => {P | let j := History.index rank halfScore 1 n P
        ε ≤ |History.total rank quarterMark n j P - 1/4| ∨
        ε ≤ |History.posterior rank halfScore quarterMark n j P - 1/2|}) :=
  quarter_reports one_pos hε

theorem pool_quarter (hε : 0 < ε) :
    Tendsto (fun n => population n * (Pool.directLaw prior
      (unitDraw.prod (blockLaw prior (subpowerPool true n))) n).real
        {ζ | let P := Pool.directHistory rank (pool (subpowerPool true n)) n ζ
             let j := History.index rank halfScore 1 n P
             ε ≤ |History.total rank quarterMark n j P - 1/4| ∨
             ε ≤ |History.posterior rank halfScore quarterMark n j P - 1/2|}) atTop (𝓝 0) := by
  have ht := quarter_pool true one_pos hε
  simp only [Draws.PoolSmall,Bool.toNat_true,pow_one] at ht
  exact ht
end Example
end SectionTargets
