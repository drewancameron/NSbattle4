module

public import ParticleSharedStopped
public import ParticleSharedReadout

/-! # One finite-row error for all stops above the tolerance floor -/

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

omit [MeasurableEq X] in
/-- The floor δ may depend on n. A miss or a failure to agree through a
strict hit at any larger tolerance is charged to the same event. -/
theorem simultaneous_bound (π : Measure X) [IsProbabilityMeasure π]
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hu : ∀ x, L x ≤ B)
    (hb : 0 < b) (hl : ∀ x, z x < c → b ≤ L x) (hr : 0 < r)
    (hd : ∀ x, r ≤ ∫ w, mass (Q w) z c ∂D x) (hδ : 0 < δ) (n m : ℕ) :
    let l := completed n (4/r + 3 + Real.log (B/(δ*b) + 1))
    (directLaw π (jointLaw ρ ν m) n).real
      {ζ | ∃ t ≥ δ, ζ ∈ failedHit z L t (S.reference m) (S.finite m) n} ≤
      Real.exp (-population n) + S.failure π n m l := by
  intro l
  let T := Slice.missed z L δ (4/r + 3 + Real.log (B/(δ*b) + 1)) n
  let P := directHistory z (S.reference m) n
  let R := directHistory z (S.finite m) n
  let μ := directLaw π (jointLaw ρ ν m) n
  have ht : MeasurableSet T := Slice.measurableSet_missed S.rank hL _ _ _
  have hmiss : μ.real (P ⁻¹' T) ≤ Real.exp (-population n) := by
    have h := S.exact_miss π hL h0 hu hb hl hr hd hδ n
    unfold Measure.real at h ⊢
    rw [← (S.exact_history π n m).measure_mem_eq ht,
      ← Measure.map_apply (measurable_directHistory S.rank (measurable_exactDraw S.md S.mG) n) ht]
    exact h
  refine le_trans ?_ (add_le_add hmiss (le_refl _))
  refine (measureReal_mono ?_).trans
    (measureReal_union_le (P ⁻¹' T) {ζ | ¬ Slice.Through (P ζ) (R ζ) l})
  rintro ζ ⟨t,ht,hbad⟩
  by_contra h
  have hx : P ζ ∉ T := fun hx => h (.inl hx)
  obtain ⟨i,hi,hk,hg⟩ := not_not.mp hx
  have ha : Slice.Through (P ζ) (R ζ) l := by_contra fun hn => h (.inr hn)
  refine hbad ⟨i,hi,lt_of_le_of_lt ?_ hg,ha.mono hk⟩
  unfold History.gap
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right ht (Finset.sum_nonneg fun j _ =>
    mul_nonneg (eventWeight_succ_pos n j).le (h0 _))) _

variable {η : Measure W} [IsProbabilityMeasure η] {p q : ℝ}
    [∀ w, NullSingletonClass ((Q w).map z)]

/-- An explicit error for the uncapped comparison, uniform in the
tolerance above δ. No inference theorem for the exact move is required. -/
theorem simultaneous_exp (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q)
    (hp : p.HolderConjugate q)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hu : ∀ x, L x ≤ B)
    (hb : 0 < b) (hl : ∀ x, z x < c → b ≤ L x) (hr : 0 < r)
    (hd : ∀ x, r ≤ ∫ w, mass (Q w) z c ∂D x) (hδ : 0 < δ) (n m : ℕ) :
    let l := completed n (4/r + 3 + Real.log (B/(δ*b) + 1))
    (directLaw π (jointLaw ρ ν m) n).real
      {ζ | ∃ t ≥ δ, ζ ∈ failedHit z L t (S.reference m) (S.finite m) n} ≤
      Real.exp (-population n) + (l : ℝ) * 2 * Real.exp (2*q*l/population n) *
        (((1+1/(p-1)) / ((m : ℝ) + 1)) ^ (1/p)) :=
  (S.simultaneous_bound π hL h0 hu hb hl hr hd hδ n m).trans (add_le_add le_rfl (S.bound h hp n m _))

end Draws
end ParticleReview.Shared
