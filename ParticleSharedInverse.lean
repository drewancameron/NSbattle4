module

public import ParticleSharedBound
public import ParticleSharedFlagHits

/-! # Growing pools with bounded average reciprocal section mass

At each eligible cut keep the same auxiliary for the whole pool.
A null strict section never causes a disagreement, so the totalised
reciprocal at zero gives the correct cost. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Shared

section General

variable {X W U V : Type} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace U] [MeasurableSpace V]
    {D : Kernel X W} {Q : Kernel W X} {z L : X → ℝ}

/-- Uniformity in seed and cut is required on each positive band. The
reciprocal is integrated over the auxiliary law at the actual seed. -/
def InverseBound (D : Kernel X W) (Q : Kernel W X) (z : X → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → c ≤ 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc c 1, ∀ x,
    Integrable (fun w => (Pool.mass (Q w) z a)⁻¹) (D x) ∧
    (∫ w, (Pool.mass (Q w) z a)⁻¹ ∂D x) ≤ C

/-- The lower bound need only hold on positive sections, almost surely
in the auxiliary for each fixed cut and seed. -/
def SectionFloor (D : Kernel X W) (Q : Kernel W X) (z : X → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → c ≤ 1 → ∃ b : ℝ, 0 < b ∧ ∀ a ∈ Icc c 1, ∀ x,
    ∀ᵐ w ∂D x, Pool.mass (Q w) z a = 0 ∨ b ≤ Pool.mass (Q w) z a

theorem charge_inverse (m : ℕ) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    charge m p ≤ p⁻¹ / ((m:ℝ)+1) := by
  by_cases he : p = 0
  · simp [he,charge]
  have h := lt_of_le_of_ne hp.1 (Ne.symm he)
  rw [charge,ite_eq_right he,← one_div,div_right_comm]
  exact (le_div_iff₀' h).mpr (Pool.hold_mass_le m hp)

variable [IsMarkovKernel Q]

theorem cost_inverse (hz : Measurable z) (m : ℕ) (a : ℝ) (x : X)
    (hi : Integrable (fun w => (Pool.mass (Q w) z a)⁻¹) (D x)) :
    cost D Q m z (a,x) ≤ (∫ w, (Pool.mass (Q w) z a)⁻¹ ∂D x) / ((m:ℝ)+1) := by
  have hp (w : W) : Pool.mass (Q w) z a ∈ Icc (0:ℝ) 1 := by
    rw [mass_eq _ hz]
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  rw [← integral_div]
  exact integral_mono_of_nonneg (ae_of_all _ fun w => (charge_mem m (hp w)).1)
    (hi.div_const _) (ae_of_all _ fun w => charge_inverse m (hp w))

theorem finite_sectionFloor [Fintype W] [Nonempty W]
    (hz : Measurable z) (hp : ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ w, 0 < Pool.mass (Q w) z c) :
    SectionFloor D Q z := by
  intro c hc hc1
  obtain ⟨v,_,hv⟩ := Finset.exists_min_image Finset.univ
    (fun w => Pool.mass (Q w) z c) Finset.univ_nonempty
  refine ⟨_,hp c hc hc1 v,fun a ha x => ae_of_all _ fun w =>
    Or.inr ((hv w (Finset.mem_univ _)).trans ?_)⟩
  rw [mass_eq _ hz,mass_eq _ hz]
  exact measureReal_mono fun _ h => lt_of_lt_of_le h ha.1

variable [IsMarkovKernel D]

theorem SectionFloor.inverse (h : SectionFloor D Q z) (hz : Measurable z) :
    InverseBound D Q z := by
  intro c hc hc1
  obtain ⟨b,hb,hfloor⟩ := h c hc hc1
  refine ⟨b⁻¹,by positivity,fun a ha x => ?_⟩
  have hm : Measurable (fun w => (Pool.mass (Q w) z a)⁻¹) :=
    ((measurable_mass Q hz).comp (measurable_id.prodMk measurable_const)).inv
  have hu : ∀ᵐ w ∂D x, |(Pool.mass (Q w) z a)⁻¹| ≤ b⁻¹ := by
    filter_upwards [hfloor a ha x] with w hw
    rcases hw with he|he
    · rw [he,inv_zero,abs_zero]; positivity
    · rw [abs_of_pos (inv_pos.mpr (hb.trans_le he))]
      simpa only [one_div] using one_div_le_one_div_of_le hb he
  have hi : Integrable (fun w => (Pool.mass (Q w) z a)⁻¹) (D x) :=
    .of_bound hm.aestronglyMeasurable _ hu
  exact ⟨hi,(integral_mono_ae hi (integrable_const b⁻¹) (hu.mono fun _ h =>
    (le_abs_self _).trans h)).trans_eq (by simp)⟩

variable {ρ : Measure U} [IsProbabilityMeasure ρ] {ν : Measure V} [IsProbabilityMeasure ν]
    {π : Measure X} [IsProbabilityMeasure π] {moments : Bool} {m : ℕ → ℕ}

attribute [local irreducible] Pool.pickIndex Pool.pick

namespace Draws
variable [MeasurableEq X] (S : Draws D Q z ρ ν)

omit [IsMarkovKernel D] in
/-- With bounded reciprocal averages the original fast growth threshold
suffices. No atomlessness or identity between the joint laws is required. -/
theorem comparison_inverse (hi : InverseBound D Q z) (hm : Growing.Fast moments m)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hj : Slice.Inference π (ρ.prod unitDraw) z (exactDraw S.d S.G) L) :
    Growing.Comparison moments π (ρ.prod unitDraw) (fun n => ρ.prod (Pool.blockLaw ν (m n)))
      z L (exactDraw S.d S.G) (fun n => Pool.auxiliary (m n) z S.d S.g) := by
  refine Growing.compare_of_rate (μ := fun n => jointLaw ρ ν (m n))
    (F := fun n => S.reference (m n)) (G := fun n => S.finite (m n))
    S.rank hL h0 hj (fun n => S.measurable_reference (m n)) (fun n => S.measurable_finite (m n))
    (fun n => Pool.measurable_auxiliary (m n) S.rank S.md S.mg)
    (fun n => S.exact_history π n (m n)) (fun n => S.pool_history π n (m n)) hm ?_
  intro c hc hc1
  obtain ⟨C,hC,hbound⟩ := hi c hc hc1
  refine ⟨C,hC,fun n a hca ha x => ?_⟩
  obtain ⟨hint,hle⟩ := hbound a ⟨hca,ha⟩ x
  exact (S.step_bound (m n) a x).trans ((cost_inverse S.rank (m n) a x hint).trans
    (div_le_div_of_nonneg_right hle (by positivity)))

theorem comparison_floor (h : SectionFloor D Q z) (hm : Growing.Fast moments m)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hj : Slice.Inference π (ρ.prod unitDraw) z (exactDraw S.d S.G) L) :
    Growing.Comparison moments π (ρ.prod unitDraw) (fun n => ρ.prod (Pool.blockLaw ν (m n)))
      z L (exactDraw S.d S.G) (fun n => Pool.auxiliary (m n) z S.d S.g) :=
  S.comparison_inverse (h.inverse S.rank) hm hL h0 hj

end Draws

end General

namespace Flag
open Slice.Example
variable {moments : Bool} {m : ℕ → ℕ}

theorem section_floor : SectionFloor D Q z := by
  apply finite_sectionFloor measurable_z
  intro c hc hc1 w
  cases w with
  | inl u =>
    rw [Q_inl,mass_eq _ measurable_z]
    change 0 < prior.real (z ⁻¹' Iio c)
    rw [measureReal_def,← Measure.map_apply measurable_z measurableSet_Iio,prior,uniform,
      Mix.coin_true ⟨c,hc.le,hc1⟩,ENNReal.toReal_ofReal hc.le]
    exact hc
  | inr i =>
    rw [mass_eq _ measurable_z,Q_inr,measureReal_def,
      Measure.map_apply measurable_prodMk_left (measurableSet_lt measurable_z measurable_const)]
    exact positive i c hc

/-- A single branch coin per event needs only m/N → ∞ for weak limits
or m/N² → ∞ for the actual scaled moments on this plateau. -/
theorem growing_fast (S : Draws D Q z unitDraw unitDraw) (hm : Growing.Fast moments m) :
    Growing.Comparison moments prior (unitDraw.prod unitDraw)
      (fun n => unitDraw.prod (Pool.blockLaw unitDraw (m n)))
      z score (exactDraw S.d S.G) (fun n => Pool.auxiliary (m n) z S.d S.g) :=
  S.comparison_floor section_floor hm measurable_score
    (fun x => by unfold score; split <;> norm_num) (inference S)

end Flag
end ParticleReview.Shared
