module

public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # One bounded continuous test for a finite set of separated values

The tent has height one and radius a third of the separation. At most one
value contributes when all gaps hold. Elsewhere we pay for all labels.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BoundedContinuousFunction
namespace ParticleReview.Shrinking
variable {δ : ℝ}

/-- Unit tent centred at x with radius δ/3. -/
def meshShiftTent (x : ℝ) (hδ : 0 < δ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => max 0 (1 - |y-x| / (δ / 3)))
    (continuous_const.max (continuous_const.sub
      ((continuous_id.sub continuous_const).abs.div_const _))) 1 fun y => by
        rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left ..)]
        exact max_le zero_le_one (sub_le_self _ (by positivity))

private theorem meshShiftTent_le (x y : ℝ) (hδ : 0 < δ) : meshShiftTent x hδ y ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) (by positivity)))

private theorem meshShiftTent_close {x y : ℝ} {hδ : 0 < δ}
    (h : meshShiftTent x hδ y ≠ 0) : |y-x| < δ / 3 := by
  by_contra! he
  exact h (max_eq_left (sub_nonpos.mpr ((one_le_div (by positivity)).mpr he)))

/-- Every atom at the centre contributes its full mass to the tent. -/
theorem mesh_shift_tent_atom (Q : Measure ℝ) [IsProbabilityMeasure Q] (x : ℝ) (hδ : 0 < δ) :
    Q.real {x} ≤ ∫ y, meshShiftTent x hδ y ∂Q := by
  have hs : MeasurableSet ({x} : Set ℝ) := measurableSet_singleton _
  rw [← integral_indicator_one hs]
  refine integral_mono ((integrable_const (1:ℝ)).indicator hs)
    ((meshShiftTent x hδ).integrable _) fun y => ?_
  by_cases hy : y ∈ ({x} : Set ℝ)
  · rw [indicator_of_mem hy,mem_singleton_iff.mp hy]
    change (1:ℝ) ≤ max 0 (1 - |x-x| / (δ / 3))
    simp
  · rw [indicator_of_notMem hy]
    exact le_max_left ..

private theorem mesh_shift_tent_sum {m : ℕ} (x : ℝ) (hδ : 0 < δ) (v : Fin m → ℝ)
    (h : ∀ a b, a < b → δ ≤ v a - v b) :
    (∑ i, meshShiftTent x hδ (v i)) ≤ 1 := by
  by_cases hv : ∃ i, meshShiftTent x hδ (v i) ≠ 0
  · obtain ⟨i,hi⟩ := hv
    rw [Finset.sum_eq_single i]
    · exact meshShiftTent_le x (v i) hδ
    · intro j _ hji
      by_contra hj
      have hu := abs_lt.mp (meshShiftTent_close hi)
      have hw := abs_lt.mp (meshShiftTent_close hj)
      rcases lt_or_gt_of_ne hji with h' | h'
      · linarith only [hδ,h j i h',hu.1,hw.2]
      · linarith only [hδ,h i j h',hu.2,hw.1]
    · exact fun h' => (h' (Finset.mem_univ i)).elim
  push Not at hv
  simp [hv]

/-- The exceptional cost uses outer probability. No measurability is
needed for the event used to control the gaps. -/
theorem mesh_shift_tent_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} (x : ℝ) (hδ : 0 < δ) (Y : Fin m → Ω → ℝ)
    (hY : ∀ i, Measurable (Y i)) {ε : ℝ}
    (he : P.real {ω | ¬ ∀ a b, a < b → δ ≤ Y a ω - Y b ω} ≤ ε) :
    (∑ i, ∫ ω, meshShiftTent x hδ (Y i ω) ∂P) ≤ 1 + ε * m := by
  let E := {ω | ¬ ∀ a b, a < b → δ ≤ Y a ω - Y b ω}
  let A := toMeasurable P E
  have hA : MeasurableSet A := measurableSet_toMeasurable _ _
  have hP : P.real A ≤ ε := by simpa only [A,Measure.real,measure_toMeasurable] using he
  have hi (i) (_ : i ∈ Finset.univ) :
      Integrable (fun ω => meshShiftTent x hδ (Y i ω)) P :=
    .of_bound ((meshShiftTent x hδ).continuous.measurable.comp
      (hY i)).aestronglyMeasurable _ (ae_of_all _ fun ω =>
        (meshShiftTent x hδ).norm_coe_le_norm (Y i ω))
  have ha := (integrable_const (μ := P) (m:ℝ)).indicator hA
  rw [← integral_finsetSum _ hi]
  calc
    _ ≤ ∫ ω, (1:ℝ) + A.indicator (fun _ => (m:ℝ)) ω ∂P := by
      refine integral_mono (integrable_finsetSum _ hi) ((integrable_const _).add ha) fun ω => ?_
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω]
        refine (Finset.sum_le_sum (fun i _ => meshShiftTent_le x (Y i ω) hδ)).trans ?_
        simp
      · rw [indicator_of_notMem hω,add_zero]
        exact mesh_shift_tent_sum x hδ (fun i => Y i ω)
          (of_not_not fun h => hω (subset_toMeasurable P E h))
    _ ≤ _ := by
      rw [integral_add (integrable_const _) ha,integral_const,probReal_univ,one_smul,
        integral_indicator_const _ hA,smul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hP (Nat.cast_nonneg _))

end ParticleReview.Shrinking
