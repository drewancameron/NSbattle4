module

public import ParticleSectionJointMarginal
public import ParticleSectionJointReports

/-! # Joint Gaussian laws on growing shared pools

Use the comparison of all stopped events once for the entire vector.
Every coordinate uses the same pool, hit and deadline. A vanishing
disagreement probability suffices for these weak limits. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Shared.Draws
open Pool Location Growing

variable {X W U V : Type} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace U] [MeasurableSpace V]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {ρ : Measure U} [IsProbabilityMeasure ρ] {ν : Measure V} [IsProbabilityMeasure ν]
    {π : Measure X} [IsProbabilityMeasure π] {η : Measure W} [IsProbabilityMeasure η]
    {z L : X → ℝ} {δ H : ℝ} {moments : Bool} {m : ℕ → ℕ} {p : ℕ}
    {S : Draws D Q z ρ ν}

attribute [local irreducible] Pool.pickIndex Pool.pick

def PoolJoint (S : Draws D Q z ρ ν) (π : Measure X) [IsProbabilityMeasure π]
    (m : ℕ → ℕ) (L : X → ℝ) (q : Fin p → SectionCoordinate X)
    (J : ∀ n, History X n → ℕ) (M : Matrix (Fin p) (Fin p) ℝ) :=
  TendstoInDistribution (Ω := fun n => DirectNoise X (U × Block V (m n)) n)
    (m := fun _ => Prod.instMeasurableSpace)
    (fun n ζ => let P := directHistory z (auxiliary (m n) z S.d S.g) n ζ
                WithLp.toLp 2 (fun i => (q i).value π z L (J n P) P))
    atTop id (fun n => directLaw π (ρ.prod (blockLaw ν (m n))) n)
    (multivariateGaussian 0 M)

theorem Tracks.joint_reports (ht : S.Tracks moments π m L δ)
    (run : SectionRun π (ρ.prod unitDraw) η D Q z (exactDraw S.d S.G))
    (stop : SectionStop π (ρ.prod unitDraw) z (exactDraw S.d S.G) L δ H)
    (q : Fin p → SectionCoordinate X) :
    let M := sectionJointMatrix π D Q z L q H
    M.PosSemidef ∧ S.PoolJoint π m L q (History.index z L δ) M ∧
    ∀ b : ℕ → ℝ, (∃ t > H, ∀ᶠ n in atTop, t ≤ b n) →
      S.PoolJoint π m L q (fun n => History.deadline z L δ (b n) n) M := by
  let M := sectionJointMatrix π D Q z L q H
  let R n := directHistory z (exactDraw S.d S.G) n
  have key (J : ∀ n, History X n → ℕ) (hm : ∀ n, Measurable (J n))
      (hh : ∀ n (P Q : History X n) i, 1 ≤ i → History.gap z L δ n i P < 0 →
        Slice.Through P Q i → J n P = J n Q ∧ J n P ≤ i)
      (h : SectionJointGaussian π (ρ.prod unitDraw)
        (fun n ζ i => (q i).value π z L (J n (R n ζ)) (R n ζ)) M) :
      S.PoolJoint π m L q J M := by
    refine ht.distribution
      (fun n P => WithLp.toLp 2 (fun i => (q i).value π z L (J n P) P))
      (fun n => (WithLp.measurable_toLp 2 _).comp
        (Measurable.of_eval fun i => (q i).measurable_value π S.rank stop.score (hm n)))
      ?_ h
    intro n P Q i hi hg hPQ
    obtain ⟨he,hle⟩ := hh n P Q i hi hg hPQ
    rw [← he]
    exact congrArg (WithLp.toLp 2) (funext fun j => (q j).through π z L (hPQ.mono hle))
  obtain ⟨hm,hi,hb⟩ := stop.joint_reports run q
  exact ⟨hm,key _ (History.measurable_index S.rank stop.score δ)
    (fun _ _ _ _ hk hg hPQ => hPQ.index hk hg) hi,
    fun b hc => key _ (fun n => History.measurable_deadline S.rank stop.score δ (b n) n)
      (fun n _ _ _ hk hg hPQ => hPQ.deadline hk hg (b n)) (hb b hc)⟩

end ParticleReview.Shared.Draws
