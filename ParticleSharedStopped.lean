module

public import ParticleSharedBound
public import ParticleSharedLag
public import ParticleSharedWait
public import ParticleSharedDeadline

/-! # Stopping with an averaged lower bound on one rank band -/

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

variable {b B c r δ : ℝ}

omit [IsMarkovKernel D] [IsMarkovKernel Q] [MeasurableEq X] in
private theorem at_band (hr : ∀ x, r ≤ ∫ w, mass (Q w) z c ∂D x)
    (hz : Measurable z) :
    let A : X → ℝ := fun x => if z x < c then 1 else 0
    Measurable A ∧ (∀ y v, 0 < A y → ¬0 < A v → z y < z v) ∧
      (∀ x, r ≤ ∫ w, (Q w).real {y | 0 < A y} ∂D x) := by
  intro A
  have ha (y : X) : 0 < A y ↔ z y < c := by
    unfold A
    split <;> simp_all
  refine ⟨Measurable.ite (measurableSet_lt hz measurable_const) measurable_const measurable_const,
    fun y v hy hv => ((ha y).mp hy).trans_le (le_of_not_gt (mt (ha v).mpr hv)), ?_⟩
  rw [show {y | 0 < A y} = {y | z y < c} from Set.ext ha]
  simp_rw [Shared.mass_eq _ hz] at hr
  exact hr

omit [IsProbabilityMeasure ν] [MeasurableEq X] in
/-- Only the average over the auxiliary needs a lower bound.
The score can have a zero plateau or vary arbitrarily outside the band. -/
theorem miss_small (π : Measure X) [IsProbabilityMeasure π]
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hu : ∀ x, L x ≤ B)
    (hb : 0 < b) (hl : ∀ x, z x < c → b ≤ L x) (hr : 0 < r)
    (hd : ∀ x, r ≤ ∫ w, mass (Q w) z c ∂D x) (hδ : 0 < δ) :
    ∃ H : ℝ, 0 ≤ H ∧ Slice.Small π (ρ.prod unitDraw) z (exactDraw S.d S.G)
      (Slice.missed z L δ H) := by
  obtain ⟨ha,ho,hp⟩ := at_band hd S.rank
  exact deadline π _ S.rank hL (measurable_exactDraw S.md S.mG) h0 hu hb hl hr
    (S.waiting_exp π ha ho hr hp) (S.antitone π) hδ

omit [IsProbabilityMeasure ν] [MeasurableEq X] in
theorem exact_miss (π : Measure X) [IsProbabilityMeasure π]
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hu : ∀ x, L x ≤ B)
    (hb : 0 < b) (hl : ∀ x, z x < c → b ≤ L x) (hr : 0 < r)
    (hd : ∀ x, r ≤ ∫ w, mass (Q w) z c ∂D x) (hδ : 0 < δ) (n : ℕ) :
    ((directLaw π (ρ.prod unitDraw) n).map (directHistory z (exactDraw S.d S.G) n)).real
      (Slice.missed z L δ (4/r + 3 + Real.log (B/(δ*b) + 1)) n) ≤ Real.exp (-population n) := by
  obtain ⟨ha,ho,hp⟩ := at_band hd S.rank
  exact deadline_exp π _ S.rank hL (measurable_exactDraw S.md S.mG) h0 hu hb hl hr
    (S.waiting_exp π ha ho hr hp) (S.antitone π) hδ n

omit [MeasurableEq X] in
/-- Direct, finite-row miss estimate for each positive pool size. -/
theorem pool_miss (π : Measure X) [IsProbabilityMeasure π]
    {m : ℕ} (hm : 0 < m)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hu : ∀ x, L x ≤ B)
    (hb : 0 < b) (hl : ∀ x, z x < c → b ≤ L x) (hr : 0 < r)
    (hd : ∀ x, r ≤ ∫ w, mass (Q w) z c ∂D x) (hδ : 0 < δ) (n : ℕ) :
    ((directLaw π (ρ.prod (blockLaw ν m)) n).map (directHistory z (auxiliary m z S.d S.g) n)).real
      (Slice.missed z L δ (4/(m*r/(m+1)) + 3 + Real.log (B/(δ*b) + 1)) n) ≤ Real.exp (-population n) := by
  obtain ⟨ha,ho,hp⟩ := at_band hd S.rank
  exact deadline_exp π _ S.rank hL (measurable_auxiliary m S.rank S.md S.mg) h0 hu hb hl
    (q := m*r/(m+1)) (by positivity) (S.pool_waiting_exp π hm ha ho hr hp)
    (fun n => ae_of_all _ (S.antitone_pool m n)) hδ n

variable {η : Measure W} [IsProbabilityMeasure η] {p q H : ℝ}
    {moments : Bool} {m : ℕ → ℕ} [∀ w, NullSingletonClass ((Q w).map z)]

/-- Agreement through a common strict post-replacement hit. -/
theorem stopped (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q)
    (hp : p.HolderConjugate q) (hm : Shared.Fast p moments m)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hu : ∀ x, L x ≤ B)
    (hb : 0 < b) (hl : ∀ x, z x < c → b ≤ L x) (hr : 0 < r)
    (hd : ∀ x, r ≤ ∫ w, mass (Q w) z c ∂D x) (hδ : 0 < δ) :
    Agree moments π (fun n => jointLaw ρ ν (m n)) z
      (fun n => S.reference (m n)) (fun n => S.finite (m n)) L δ := by
  obtain ⟨H,hH,miss⟩ := S.miss_small π hL h0 hu hb hl hr hd hδ
  exact S.agreement h hp hm hL hH miss

end Draws
end ParticleReview.Shared
