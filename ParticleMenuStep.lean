module

public import ParticleTwinPeaks
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.Kernel.Invariance

/-! # A symmetric random walk with rejection on the physical unit interval

Each attempt proposes `x + h` or `x - h` with equal probability. A proposal
outside the open unit interval is rejected and the walker stays at `x`.
The fit and the transition act on the actual prior `unitDraw`, so the
mutation meets the boundary of the support. Reversibility pairs the accepted
part of the `h` move with the accepted part of the `-h` move by translation.
The rejected parts stay on the diagonal. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
open scoped ENNReal
namespace ParticleReview.Menu

/-- One deterministic move by `h` with rejection outside the open unit interval. -/
def step (h x : ℝ) : ℝ := if x + h ∈ Set.Ioo (0:ℝ) 1 then x + h else x

theorem measurable_step (h : ℝ) : Measurable (step h) :=
  Measurable.ite ((measurable_id.add_const h) measurableSet_Ioo)
    (measurable_id.add_const h) measurable_id

theorem step_of_mem {h x : ℝ} (hx : x + h ∈ Ioo (0:ℝ) 1) : step h x = x + h := ite_eq_left hx

theorem step_of_notMem {h x : ℝ} (hx : x + h ∉ Ioo (0:ℝ) 1) : step h x = x := ite_eq_right hx

@[simp] theorem step_zero (x : ℝ) : step 0 x = x := by simp [step]

/-- The move never leaves the open unit interval. -/
theorem step_mem (h : ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : step h x ∈ Ioo (0:ℝ) 1 := by
  unfold step
  split_ifs with hm
  · exact hm
  · exact hx

/-- An accepted move by `h` is undone by an accepted move by `-h`. -/
theorem step_neg_step {h x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hm : x + h ∈ Ioo (0:ℝ) 1) :
    step (-h) (step h x) = x := by
  rw [step_of_mem hm, step_of_mem (by rwa [add_neg_cancel_right]), add_neg_cancel_right]

/-- The symmetric walk. Each attempt proposes `h` or `-h` with probability one half. -/
def intervalWalk (h : ℝ) : Kernel ℝ ℝ where
  toFun x := (2⁻¹ : ℝ≥0∞) • Measure.dirac (step h x) +
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (step (-h) x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((Kernel.measurable_coe (Kernel.deterministic (step h) (measurable_step h))
        hs).const_mul _).add
      ((Kernel.measurable_coe (Kernel.deterministic (step (-h)) (measurable_step (-h)))
        hs).const_mul _)

theorem intervalWalk_apply (h x : ℝ) :
    intervalWalk h x = (2⁻¹ : ℝ≥0∞) • Measure.dirac (step h x) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (step (-h) x) := rfl

theorem intervalWalk_apply' (h x : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    intervalWalk h x B = 2⁻¹ * (step h ⁻¹' B).indicator 1 x +
      2⁻¹ * (step (-h) ⁻¹' B).indicator 1 x := by
  rw [intervalWalk_apply, Measure.coe_add, Measure.coe_smul, Measure.coe_smul, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hB,
    Measure.dirac_apply' _ hB]
  rfl

instance (h : ℝ) : IsMarkovKernel (intervalWalk h) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [intervalWalk_apply, Measure.coe_add, Measure.coe_smul, Measure.coe_smul, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, measure_univ, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two

theorem intervalWalk_neg (h : ℝ) : intervalWalk (-h) = intervalWalk h := by
  ext x : 1
  rw [intervalWalk_apply, intervalWalk_apply, neg_neg, add_comm]

/-- From a seed in the open unit interval every attempt stays there. -/
theorem intervalWalk_unit (h : ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    intervalWalk h x (Ioo (0:ℝ) 1) = 1 := by
  rw [intervalWalk_apply' h x measurableSet_Ioo,
    indicator_of_mem (show x ∈ step h ⁻¹' Ioo (0:ℝ) 1 from step_mem h hx),
    indicator_of_mem (show x ∈ step (-h) ⁻¹' Ioo (0:ℝ) 1 from step_mem (-h) hx)]
  simpa using ENNReal.inv_two_add_inv_two

/-- Seeds in `A` whose move by `h` is accepted and lands in `B`. -/
def accepted (h : ℝ) (A B : Set ℝ) : Set ℝ :=
  (Ioo (0:ℝ) 1 ∩ A) ∩ (fun x => x + h) ⁻¹' (Ioo (0:ℝ) 1 ∩ B)

/-- Seeds in `C` whose move by `h` is rejected. -/
def rejected (h : ℝ) (C : Set ℝ) : Set ℝ :=
  (Ioo (0:ℝ) 1 ∩ C) \ (fun x => x + h) ⁻¹' Ioo (0:ℝ) 1

theorem measurableSet_accepted (h : ℝ) {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) : MeasurableSet (accepted h A B) :=
  (measurableSet_Ioo.inter hA).inter
    ((measurable_id.add_const h) (measurableSet_Ioo.inter hB))

theorem measurableSet_rejected (h : ℝ) {C : Set ℝ} (hC : MeasurableSet C) :
    MeasurableSet (rejected h C) :=
  (measurableSet_Ioo.inter hC).diff ((measurable_id.add_const h) measurableSet_Ioo)

theorem disjoint_accepted_rejected (h : ℝ) (A B C : Set ℝ) :
    Disjoint (accepted h A B) (rejected h C) :=
  Set.disjoint_left.mpr fun _ ha hr => hr.2 ha.2.1

/-- On the support the one-sided flux splits into accepted and rejected seeds. -/
theorem step_preimage_inter (h : ℝ) (A B : Set ℝ) :
    (step h ⁻¹' B ∩ A) ∩ Ioo (0:ℝ) 1 = accepted h A B ∪ rejected h (A ∩ B) := by
  ext x
  by_cases hm : x + h ∈ Ioo (0:ℝ) 1
  · simp only [mem_inter_iff, mem_preimage, step_of_mem hm, accepted, rejected, mem_union,
      mem_sdiff, hm, true_and, not_true_eq_false, and_false, or_false]
    tauto
  · simp only [mem_inter_iff, mem_preimage, step_of_notMem hm, accepted, rejected, mem_union,
      mem_sdiff, hm, false_and, and_false, not_false_eq_true, and_true, false_or]
    tauto

/-- Translation by `h` carries the accepted `h` moves from `B` to `A` onto the
accepted `-h` moves from `A` to `B`. -/
theorem accepted_preimage (h : ℝ) (A B : Set ℝ) :
    (fun x => x + h) ⁻¹' accepted (-h) A B = accepted h B A := by
  ext x
  simp only [accepted, mem_preimage, mem_inter_iff, add_neg_cancel_right]
  tauto

theorem volume_accepted_swap (h : ℝ) (A B : Set ℝ) :
    volume (accepted h B A) = volume (accepted (-h) A B) := by
  rw [← accepted_preimage, measure_preimage_add_right]

/-- The prior flux of one deterministic move. -/
theorem unitDraw_step_flux (h : ℝ) {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    unitDraw (step h ⁻¹' B ∩ A) =
      volume (accepted h A B) + volume (rejected h (A ∩ B)) := by
  rw [unitDraw, Measure.restrict_apply ((measurable_step h hB).inter hA),
    step_preimage_inter, measure_union (disjoint_accepted_rejected h A B _)
      (measurableSet_rejected h (hA.inter hB))]

/-- The prior flux of the symmetric walk through a pair of measurable sets. -/
theorem intervalWalk_flux (h : ℝ) {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    ∫⁻ x in A, intervalWalk h x B ∂unitDraw =
      2⁻¹ * (volume (accepted h A B) + volume (rejected h (A ∩ B))) +
      2⁻¹ * (volume (accepted (-h) A B) + volume (rejected (-h) (A ∩ B))) := by
  have hp (g : ℝ) : MeasurableSet (step g ⁻¹' B) := measurable_step g hB
  have hm (g : ℝ) : Measurable ((step g ⁻¹' B).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator (hp g)
  simp only [intervalWalk_apply' h _ hB]
  rw [lintegral_add_left ((hm h).const_mul _), lintegral_const_mul _ (hm h),
    lintegral_const_mul _ (hm (-h)), lintegral_indicator_one (hp h),
    lintegral_indicator_one (hp (-h)), Measure.restrict_apply (hp h),
    Measure.restrict_apply (hp (-h)), unitDraw_step_flux h hA hB,
    unitDraw_step_flux (-h) hA hB]

/-- Detailed balance on the actual interval prior, for every step size. -/
theorem intervalWalk_reversible (h : ℝ) : (intervalWalk h).IsReversible unitDraw := by
  intro A B hA hB
  rw [intervalWalk_flux h hA hB, intervalWalk_flux h hB hA, volume_accepted_swap h A B,
    inter_comm B A]
  have he : volume (accepted (-h) B A) = volume (accepted h A B) := by
    simpa using volume_accepted_swap (-h) A B
  rw [he]
  ring

/-- The interval prior is invariant under the walk. -/
theorem intervalWalk_invariant (h : ℝ) : (intervalWalk h).Invariant unitDraw :=
  (intervalWalk_reversible h).invariant

/-- The two-peak report CLT with a physical walk of arbitrary fixed step size at each
attempt. Each attempt is symmetric and rejects proposals outside the unit interval. -/
theorem twinPeaks_clt {t : ℕ} (ht : 0 < t) (h : Fin t → ℝ) :
    ∃ (S : RefreshSchedule (Plateau.witness t ht)) (P : Conull.Presentation S ℝ),
      P.Realizes unitDraw (RandomRank.scoreRank unitDraw TwinPeaks.score)
        (fun i => intervalWalk (h i)) ∧ S.Reversible ∧
        P.Laws (fun i => intervalWalk (h i)) :=
  TwinPeaks.clt ht (fun i => intervalWalk (h i)) (fun _ => inferInstance)
    (fun i => intervalWalk_reversible (h i))

end ParticleReview.Menu
