module

public import Challenge

/-! # Reflection on the half-open rank interval -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace ParticleReview

/-- Reflect positive ranks and keep the minimum at rank zero. -/
def mirrorRank (z : ℝ) := if z = 0 then 0 else 1 - z

@[simp] theorem mirrorRank_zero : mirrorRank 0 = 0 := ite_eq_left rfl

theorem mirrorRank_of_ne {z : ℝ} (hz : z ≠ 0) : mirrorRank z = 1-z := ite_eq_right hz

theorem measurable_mirrorRank : Measurable mirrorRank :=
  Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const (measurable_const.sub measurable_id)

theorem mirrorRank_mem {z : ℝ} (hz : z ∈ Ico (0:ℝ) 1) : mirrorRank z ∈ Ico (0:ℝ) 1 := by
  rcases hz.1.eq_or_lt with h | h
  · simp [← h]
  rw [mirrorRank_of_ne h.ne']
  exact ⟨sub_nonneg.mpr hz.2.le,sub_lt_self _ h⟩

theorem mirrorRank_mirrorRank {z : ℝ} (hz : z ∈ Ico (0:ℝ) 1) :
    mirrorRank (mirrorRank z) = z := by
  by_cases h : z = 0
  · simp [h]
  rw [mirrorRank_of_ne h,mirrorRank_of_ne (sub_pos.mpr hz.2).ne',sub_sub_cancel]

end ParticleReview
