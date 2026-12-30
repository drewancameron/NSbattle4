module

public import ParticleIntrinsicWalk
public import ParticleIntrinsicClock
import all ConditionalBirth
import ParticleMixShared

/-! # Conditional birth probabilities averaged over the surviving labels

Fix the cloud and fresh order, so the cut and selector value are fixed.
Average first over the attempt inputs and then over the uniform parent
slot. Duplicate survivor locations keep their separate votes. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Intrinsic
open Menu

private theorem average {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    {n : ℕ} {S : Set (Fin (n+1) × Ω)} (hs : MeasurableSet S)
    {c t : ℝ} (f : Fin (n+1) → ℝ)
    (h : ∀ i, ρ.real (Prod.mk i ⁻¹' S) = c + t * (f i - c)) :
    ((uniformFinite (Fin (n+1))).prod ρ).real S =
      c + t * ((∑ i, f i) / (n+1 : ℝ) - c) := by
  rw [measureReal_def,Measure.prod_apply hs,← integral_toReal
    (measurable_measure_prodMk_left hs).aemeasurable (ae_of_all _ fun i => measure_lt_top ρ _),
    integral_uniform_seed]
  change (∑ i, ρ.real (Prod.mk i ⁻¹' S)) / (n+1 : ℝ) = _
  simp_rw [h]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  field_simp

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {z : ℝ → ℝ} {m n : ℕ} {hm : 0 < m}
    (D : Lift (Plateau.witness m hm) (μ.prod ν) (z ∘ Prod.fst) (branches μ ν m))

/-- Fresh inputs after observing the order, before drawing a parent. -/
abbrev birthInputs (hm : 0 < m) (n : ℕ) :=
  (uniformFinite (Fin (n+1))).prod
    (Measure.pi fun _ : Fin m => (Plateau.witness m hm).toSamplerData.proposal.prod unitDraw)

def birthSet (C : Selector (ℝ × Y) Mix.Weight) (k : ℕ) (X : Label n → ℝ × Y)
    (o : OrderCode n) (B : Set Y) : Set (Fin (n+1) × (Fin m → Point 2 × ℝ)) :=
  {e | (D.mixed.targetEventBirth C k X (o,e)).2 ∈ B}

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem measurableSet_birth (C : Selector (ℝ × Y) Mix.Weight)
    (k : ℕ) (X : Label n → ℝ × Y) (o : OrderCode n) {B : Set Y} (hB : MeasurableSet B) :
    MeasurableSet (birthSet D C k X o B) := by
  have := D.mixedJoint
  exact (D.mixed.measurable_targetEventBirth C k (X := fun _ => X)
    (b := fun e => (o,e)) measurable_const measurable_prodMk_left).snd hB

/-- Exact conditional probability of a second-coordinate event on the physical
birth, for any selector fixed before the parent draw. -/
theorem birth_snd (hz : Measurable z) (hu : μ.map z = unitDraw)
    (bz : ∀ x, z x ∈ Icc (0:ℝ) 1) (C : Selector (ℝ × Y) Mix.Weight)
    (k : ℕ) (X : Label n → ℝ × Y) (o : OrderCode n) {B : Set Y} (hB : MeasurableSet B) :
    let a := z (X (victimRank (z ∘ Prod.fst) X o)).1
    (birthInputs hm n).real (birthSet D C k X o B) =
      ν.real B + (1 - (C.c n k X o : ℝ) * a)^m *
        (physicalMean (z ∘ Prod.fst) (fun x => B.indicator (fun _ => (1:ℝ)) x.2) X o -
          ν.real B) := by
  intro a
  let v := victimRank (z ∘ Prod.fst) X o
  let ρ := Measure.pi fun _ : Fin m => (Plateau.witness m hm).toSamplerData.proposal.prod unitDraw
  refine average ρ (measurableSet_birth D C k X o hB)
    (fun i => B.indicator (fun _ => (1:ℝ)) (X (v.succAbove i)).2) (fun i => ?_)
  let F := fun e : Fin m → Point 2 × ℝ => D.mixed.targetEventBirth C k X (o,i,e)
  have := D.mixedJoint
  have hf : Measurable F := D.mixed.measurable_targetEventBirth C k
    (X := fun _ => X) (b := fun e => (o,i,e)) measurable_const
    (measurable_const.prodMk measurable_prodMk_left)
  change ρ.real (F ⁻¹' (Prod.snd ⁻¹' B)) = _
  rw [← map_measureReal_apply hf (measurable_snd hB)]
  have he : ρ.map F = (accepted μ ν z a (C.c n k X o) ^ m) (X (v.succAbove i)) :=
    birth_law D hz C k X o i
  rw [he,accepted_snd μ ν hz a _ _ _ hB,(uniform_cut hz hu (bz (X v).1)).1]

/-- If the surviving labels miss B, only a passing full redraw can enter B. -/
theorem birth_missing (hz : Measurable z) (hu : μ.map z = unitDraw)
    (bz : ∀ x, z x ∈ Icc (0:ℝ) 1) (C : Selector (ℝ × Y) Mix.Weight)
    (k : ℕ) (X : Label n → ℝ × Y) (o : OrderCode n) {B : Set Y} (hB : MeasurableSet B)
    (hmiss : ∀ i : Fin (n+1), (X ((victimRank (z ∘ Prod.fst) X o).succAbove i)).2 ∉ B) :
    let a := z (X (victimRank (z ∘ Prod.fst) X o)).1
    (birthInputs hm n).real (birthSet D C k X o B) =
      ν.real B * (1 - (1 - (C.c n k X o : ℝ) * a)^m) := by
  intro a
  rw [birth_snd D hz hu bz C k X o hB,physicalMean]
  simp only [indicator_of_notMem (hmiss _),Finset.sum_const_zero,zero_div]
  unfold a
  ring

theorem birth_missing_pos (hz : Measurable z) (hu : μ.map z = unitDraw)
    (bz : ∀ x, z x ∈ Icc (0:ℝ) 1) (C : Selector (ℝ × Y) Mix.Weight)
    (k : ℕ) (X : Label n → ℝ × Y) (o : OrderCode n) {B : Set Y} (hB : MeasurableSet B)
    (hmiss : ∀ i : Fin (n+1), (X ((victimRank (z ∘ Prod.fst) X o).succAbove i)).2 ∉ B)
    (hp : 0 < (C.c n k X o : ℝ)) (ha : 0 < z (X (victimRank (z ∘ Prod.fst) X o)).1)
    (hν : 0 < ν.real B) :
    0 < (birthInputs hm n).real (birthSet D C k X o B) := by
  rw [birth_missing D hz hu bz C k X o hB hmiss]
  refine mul_pos hν (sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr ?_)
    (sub_lt_self _ (mul_pos hp ha)) hm.ne'))
  exact (mul_le_of_le_one_left ha.le (C.c n k X o).2.2).trans (bz _).2

end ParticleReview.Intrinsic
