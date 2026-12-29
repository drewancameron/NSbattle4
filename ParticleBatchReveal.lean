module

public import ParticleBatchBirth
import all ParticleBatchBirth
import all ParticleAdaptiveBirth

/-! # Revealing the two births in sequence

The first block, or any measurable observation of it and the history,
can be revealed without changing the second child's conditional kernel.
The first child never enters the second child's parent pool. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Batch

variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem conditional_reveal {Ω H Z Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace Z] [MeasurableSpace A]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure H} [IsFiniteMeasure ν]
    {Q : Measure Z} [IsProbabilityMeasure Q] {X : Ω → H} {U : Ω → Z × Z}
    (hp : MeasurePreserving (fun ω => (X ω,U ω)) μ (ν.prod (Q.prod Q)))
    {F : H × Z → Y} (hF : Measurable F) {W : Ω → Y × Y}
    (he : ∀ ω, W ω = (F (X ω,(U ω).1),F (X ω,(U ω).2)))
    (K : Kernel H Y) [IsMarkovKernel K] (hK : ∀ h, K h = Q.map fun z => F (h,z))
    {G : H × Z → A} (hG : Measurable G) {V : Ω → A} (hv : ∀ ω, V ω = G (X ω,(U ω).1)) :
    (fun ω => condDistrib (fun ξ => (W ξ).2) (fun ξ => (X ξ,V ξ)) μ (X ω,V ω)) =ᵐ[μ]
      fun ω => K (X ω) := by
  let T (p : H × Z) := (p.1,G p)
  have ht : MeasurePreserving T (ν.prod Q) ((ν.prod Q).map T) :=
    ⟨measurable_fst.prodMk hG,rfl⟩
  have hp' : MeasurePreserving (fun ω => ((X ω,V ω),(U ω).2)) μ
      (((ν.prod Q).map T).prod Q) := by
    rw [funext hv]
    exact (ht.prod (MeasurePreserving.id Q)).comp
      ((measurePreserving_prodAssoc ν Q Q).symm.comp hp)
  let L : Kernel (H × A) Y := K.comap (Prod.fst : H × A → H) measurable_fst
  let D (p : (H × A) × Z) := F (p.1.1,p.2)
  have hd : Measurable D := hF.comp (measurable_fst.fst.prodMk measurable_snd)
  have hy (ω) : (W ω).2 = D ((X ω,V ω),(U ω).2) := congrArg Prod.snd (he ω)
  exact AdaptiveRule.conditional_draw (X := fun ω => (X ω,V ω)) (U := fun ω => (U ω).2)
    (W := fun ω => (W ω).2) hp' hd hy L (fun h => hK h.1)

private theorem condDistrib_birth_reveal (n k : ℕ) {A : Type*} [MeasurableSpace A]
    {G : History M n k × Block M n → A} (hG : Measurable G) {V : Noise M n → A}
    (hv : ∀ ω, V ω = G (history M n k ω,(ω.2 k).2.1)) :
    (fun ω => condDistrib (fun ξ => (birth S n ξ (k+1)).2) (fun ξ => (history M n k ξ,V ξ))
      (runLaw M n) (history M n k ω,V ω)) =ᵐ[runLaw M n]
      fun ω => childLaw S (live S n ω k) (ω.2 k).1 := by
  have hc := conditional_reveal (X := history M n k) (Q := blockLaw M n)
    (W := fun ω => birth S n ω (k+1)) (U := fun ω => (ω.2 k).2)
    (history_fresh_preserving M n k) (measurable_histDraw S n k) (histDraw_birth S n k)
    (histKernel S n k) (histKernel_eq S n k) hG hv
  exact hc.trans (Filter.Eventually.of_forall (histKernel_apply S n k))

/-- The full first block includes the first parent index and all attempts. -/
theorem condDistrib_snd_given_block (n k : ℕ) :
    let H (ω : Noise M n) := (history M n k ω,(ω.2 k).2.1)
    (fun ω => condDistrib (fun ξ => (birth S n ξ (k+1)).2) H (runLaw M n) (H ω)) =ᵐ[runLaw M n]
      fun ω => childLaw S (live S n ω k) (ω.2 k).1 :=
  condDistrib_birth_reveal S n k (V := fun ω => (ω.2 k).2.1) measurable_snd (fun _ => rfl)

/-- Revealing only the first newborn position also leaves the prediction unchanged. -/
theorem condDistrib_snd_given_fst (n k : ℕ) :
    let H (ω : Noise M n) := (history M n k ω,(birth S n ω (k+1)).1)
    (fun ω => condDistrib (fun ξ => (birth S n ξ (k+1)).2) H (runLaw M n) (H ω)) =ᵐ[runLaw M n]
      fun ω => childLaw S (live S n ω k) (ω.2 k).1 :=
  condDistrib_birth_reveal S n k (V := fun ω => (birth S n ω (k+1)).1)
    (measurable_histDraw S n k) (fun ω => congrArg Prod.fst (histDraw_birth S n k ω))

end ParticleReview.Batch
