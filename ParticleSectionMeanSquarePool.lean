module

public import ParticleSectionMeanSquareCompare
public import ParticleSectionMeanSquareGap
public import ParticleSectionMeanSquareStops
public import ParticleSectionJointPool

/-! # Actual scaled bias and covariance on growing pools

With o(1/N) agreement error, compare two bounded statistics and their
product on their original scales. The two row laws may have different
event spaces. No comparison of moments of unbounded statistics is used. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Shared.Draws
open Pool Location Growing

variable {X W U V : Type} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace U] [MeasurableSpace V]
    {D : Kernel X W} {Q : Kernel W X}
    {ρ : Measure U} [IsProbabilityMeasure ρ] {ν : Measure V} [IsProbabilityMeasure ν]
    {π : Measure X} [IsProbabilityMeasure π] {η : Measure W} [IsProbabilityMeasure η]
    {z L : X → ℝ} {δ H : ℝ} {m : ℕ → ℕ} {S : Draws D Q z ρ ν}

attribute [local irreducible] Pool.pickIndex Pool.pick

def PoolMoments (S : Draws D Q z ρ ν) (π : Measure X) [IsProbabilityMeasure π]
    (m : ℕ → ℕ) (L : X → ℝ) (q r : SectionCoordinate X)
    (J : ∀ n, History X n → ℕ) (C : ℝ) :=
  let T (a : SectionCoordinate X) (n : ℕ) (ζ : DirectNoise X (U × Block V (m n)) n) :=
    let P := directHistory z (auxiliary (m n) z S.d S.g) n ζ
    a.statistic z L (J n P) P
  SectionMoments (A := fun n => DirectNoise X (U × Block V (m n)) n)
    (fun n => directLaw π (ρ.prod (blockLaw ν (m n))) n) (T q) (T r) (q.centre π L) C

private theorem Tracks.pair (ht : S.Tracks true π m L δ)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (q r : SectionCoordinate X)
    (J : ∀ n, History X n → ℕ) (hm : ∀ n, Measurable (J n))
    (hh : ∀ n (P Q : History X n) i, 1 ≤ i → History.gap z L δ n i P < 0 →
      Slice.Through P Q i → J n P = J n Q ∧ J n P ≤ i) {C : ℝ}
    (he : SectionMoments (directLaw π (ρ.prod unitDraw))
      (fun n ζ => let P := directHistory z (exactDraw S.d S.G) n ζ; q.statistic z L (J n P) P)
      (fun n ζ => let P := directHistory z (exactDraw S.d S.G) n ζ; r.statistic z L (J n P) P)
      (q.centre π L) C) :
    S.PoolMoments π m L q r J C := by
  let T (a : SectionCoordinate X) (n : ℕ) (P : History X n) := a.statistic z L (J n P) P
  let R n := directHistory z (exactDraw S.d S.G) n
  let A n := directHistory z (auxiliary (m n) z S.d S.g) n
  have hT (a : SectionCoordinate X) n : Measurable (T a n) :=
    a.statistic_measurable S.rank hL (hm n)
  have hB (a : SectionCoordinate X) : ∃ K : ℝ, ∀ n P, |T a n P| ≤ K := by
    obtain ⟨K,hK⟩ := a.statistic_bound z h0
    exact ⟨K,fun n P => hK n _ P⟩
  have hP (a : SectionCoordinate X) n (P Q : History X n) i (hi : 1 ≤ i)
      (hg : History.gap z L δ n i P < 0) (hPQ : Slice.Through P Q i) :
      T a n P = T a n Q := by
    obtain ⟨he,hle⟩ := hh n P Q i hi hg hPQ
    unfold T
    rw [← he]
    exact a.statistic_through z L (hPQ.mono hle)
  have hx (a : SectionCoordinate X) n :
      MemLp (fun ζ => T a n (R n ζ)) 2 (directLaw π (ρ.prod unitDraw) n) :=
    .of_bound ((hT a n).comp (Pool.measurable_directHistory S.rank
      (measurable_exactDraw S.md S.mG) n)).aestronglyMeasurable _
        (ae_of_all _ fun ζ => (hB a).choose_spec n _)
  have hy (a : SectionCoordinate X) n :
      MemLp (fun ζ => T a n (A n ζ)) 2 (directLaw π (ρ.prod (blockLaw ν (m n))) n) :=
    .of_bound ((hT a n).comp (Pool.measurable_directHistory S.rank
      (measurable_auxiliary (m n) S.rank S.md S.mg) n)).aestronglyMeasurable _
        (ae_of_all _ fun ζ => (hB a).choose_spec n _)
  refine section_moment_gap (hx q) (hx r) (hy q) (hy r)
    ⟨_,fun n ζ => (hB q).choose_spec n _⟩ ⟨_,fun n ζ => (hB r).choose_spec n _⟩
    (ht.expectation _ (hT q) (hB q) (hP q)) (ht.expectation _ (hT r) (hB r) (hP r))
    (ht.expectation (fun n P => T q n P * T r n P) (fun n => (hT q n).mul (hT r n)) ?_ ?_)
    he.1 he.2
  · obtain ⟨B,hb⟩ := hB q
    obtain ⟨K,hk⟩ := hB r
    refine ⟨B*K,fun n P => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hb n P) (hk n P) (abs_nonneg _) ((abs_nonneg _).trans (hb n P))
  · intro n P Q i hi hg hPQ
    rw [hP q n P Q i hi hg hPQ,hP r n P Q i hi hg hPQ]

theorem Tracks.joint_moments [IsMarkovKernel D] [IsMarkovKernel Q]
    (ht : S.Tracks true π m L δ)
    (run : SectionRun π (ρ.prod unitDraw) η D Q z (exactDraw S.d S.G))
    (stop : SectionStop π (ρ.prod unitDraw) z (exactDraw S.d S.G) L δ H)
    (h0 : ∀ x, 0 ≤ L x) (q r : SectionCoordinate X) :
    let C := sectionResponseCov π D Q z (q.effective π L) (r.effective π L) H
    S.PoolMoments π m L q r (History.index z L δ) C ∧
    ∀ b : ℕ → ℝ, (∃ t > H, ∀ᶠ n in atTop, t ≤ b n) →
      S.PoolMoments π m L q r (fun n => History.deadline z L δ (b n) n) C := by
  obtain ⟨hi,hb⟩ := stop.joint_moments run h0 q r
  exact ⟨ht.pair stop.score h0 q r _ (History.measurable_index S.rank stop.score δ)
    (fun _ _ _ _ hk hg hPQ => hPQ.index hk hg) hi,
    fun b hc => ht.pair stop.score h0 q r _
      (fun n => History.measurable_deadline S.rank stop.score δ (b n) n)
      (fun n _ _ _ hk hg hPQ => hPQ.deadline hk hg (b n)) (hb b hc)⟩

end ParticleReview.Shared.Draws
