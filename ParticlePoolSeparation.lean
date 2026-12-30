module

public import ParticlePoolFormula
public import ParticleMixDraw

/-! # Changing the cut changes the intensity on a common interior set

Two candidates suffice to separate uniform pool choice from one fixed
proposal followed by a strict destination test. The seed lies inside
both cuts and outside the test set. This does not test longer fixed schedules.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.Pool

/-- Test for the bottom quarter of the uniform rank law. -/
def quarter (y : ℝ) : ℝ := if y < 1/4 then 1 else 0

private theorem mass_uniform {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    mass unitDraw id a = a := by
  change (∫ y, (Iio a).indicator (fun _ => (1:ℝ)) y ∂unitDraw) = a
  rw [integral_indicator measurableSet_Iio, setIntegral_const, Measure.real_def,
    Mix.coin_true ⟨a,ha⟩, ENNReal.toReal_ofReal ha.1, smul_eq_mul, mul_one]

private theorem quarter_pool {a : ℝ} (ha : a ∈ Icc (1/2:ℝ) 1) :
    op unitDraw 2 id a quarter (1/3) = (3-a)/12 := by
  have h : 1/4 < a := lt_of_lt_of_le (by norm_num) ha.1
  have hm : Measurable quarter := Measurable.ite (measurableSet_lt measurable_id
    measurable_const) measurable_const measurable_const
  have hb : ∀ y, |quarter y| ≤ 1 := by intro y; unfold quarter; split <;> simp
  have he : (∫ y, if id y < a then quarter y else 0 ∂unitDraw) = 1/4 := by
    refine Eq.trans ?_ (mass_uniform (a := 1/4) (by norm_num))
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y < 1/4
    · simp only [id, quarter, hy.trans h, ↓reduceIte]
    · simp only [id, quarter, hy, ↓reduceIte, ite_self]
  rw [op_eq unitDraw 2 measurable_id hm hb, he, mass_uniform
    (show a ∈ Icc (0:ℝ) 1 from ⟨le_trans (by norm_num) ha.1, ha.2⟩)]
  norm_num [quarter, rate, Finset.sum_range_succ]
  ring

/-- Exact probabilities for the same seed and test at the two cuts. -/
theorem two_cuts :
    op unitDraw 2 id (1/2) quarter (1/3) = 5/24 ∧
    op unitDraw 2 id (3/4) quarter (1/3) = 3/16 := by
  rw [quarter_pool (a := 1/2) (by norm_num), quarter_pool (a := 3/4) (by norm_num)]
  norm_num

/-- Even an arbitrary proposal measure at this single seed fails to
represent both pool transitions with one strict test. -/
theorem no_fixed_proposal (ν : Measure ℝ) :
    ¬ ∀ a ∈ ({1/2, 3/4} : Set ℝ), op unitDraw 2 id a quarter (1/3) =
      ∫ y, quarter (if y < a then y else 1/3) ∂ν := by
  intro h
  have e : (fun y => quarter (if y < 1/2 then y else 1/3)) =
      (fun y => quarter (if y < 3/4 then y else 1/3)) := by
    funext y
    unfold quarter
    split_ifs <;> first | rfl | linarith
  have h1 := h (1/2) (by simp)
  have h2 := h (3/4) (by simp)
  rw [two_cuts.1, e, ← h2, two_cuts.2] at h1
  norm_num at h1

end ParticleReview.Pool
