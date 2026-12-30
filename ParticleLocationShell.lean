module

public import ParticleLocationBounds
public import ParticleLocationDisc

/-! # The average discrepancy of two fitted ellipses

Two shapes disagree about a displacement only inside a thin shell
around the boundary of one ellipse. An accepted displacement lies in
the fixed displacement square, where the level changes by at most
twenty times the parameter distance. The shell has small area
uniformly over the seed, including seeds outside the prior support. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace ParticleReview.Location
open Gate

/-- Destinations whose displacement from the seed is accepted by
exactly one of the two ellipses. -/
def changeSet (p q : Shape) (x : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {y | ¬ (y - x ∈ region p ↔ y - x ∈ region q)}

theorem measurable_changeSet (p q : Shape) (x : ℝ × ℝ) :
    MeasurableSet (changeSet p q x) := by
  have hm (p : Shape) : MeasurableSet {y : ℝ × ℝ | y - x ∈ region p} :=
    (measurable_id.sub measurable_const) (measurableSet_region p)
  exact ((hm p).iff (hm q)).compl

/-- A displacement on which the two ellipses disagree lies in the
displacement square and in the shell of the first ellipse. -/
theorem mismatch (p q : Shape) (z : ℝ × ℝ) (h : ¬ (z ∈ region p ↔ z ∈ region q)) :
    |4 * level p z - 1| ≤ 80 * dist p q ∧ z ∈ Hard.box := by
  change ¬ (level p z < 1/4 ↔ level q z < 1/4) at h
  by_cases hp : level p z < 1/4
  · have hq : ¬ level q z < 1/4 := fun hq => h ⟨fun _ => hq,fun _ => hp⟩
    have hb := level_box p hp
    obtain ⟨l,-⟩ := abs_le.mp (level_lip p q hb)
    refine ⟨?_,hb⟩
    rw [abs_le]
    constructor <;> linarith only [hp,not_lt.mp hq,l,dist_nonneg (x := p) (y := q)]
  · have hq : level q z < 1/4 := by
      by_contra hq
      exact h ⟨fun hp' => absurd hp' hp,fun hq' => absurd hq' hq⟩
    have hb := level_box q hq
    obtain ⟨-,u⟩ := abs_le.mp (level_lip p q hb)
    refine ⟨?_,hb⟩
    rw [abs_le]
    constructor <;> linarith only [not_lt.mp hp,hq,u,dist_nonneg (x := p) (y := q)]

theorem change_bound (p q : Shape) (x : ℝ × ℝ) :
    CurvedRidge.prior.real (changeSet p q x) ≤ 640 * dist p q := by
  let f : ℝ × ℝ → ℝ := fun z => 4 * level p z
  have hf : Continuous f := continuous_const.mul (continuous_level p)
  have hh : ∀ t : ℝ, ∀ z, f (t • z) = t^2 * f z := by
    intro t z
    change 4 * level p (t • z) = t^2 * (4 * level p z)
    rw [level_smul]
    ring
  let S : Set (ℝ × ℝ) := {z | |f z - 1| ≤ 80 * dist p q}
  have hm : MeasurableSet S := measurableSet_le
    (continuous_abs.comp (hf.sub continuous_const)).measurable measurable_const
  have h := Hard.prior_sub_box x hm
  rw [inter_comm] at h
  have hs : changeSet p q x ⊆ {y | y - x ∈ S ∧ y - x ∈ Hard.box} :=
    fun y hy => mismatch p q (y - x) hy
  refine (measureReal_mono hs).trans (h.trans ?_)
  exact (Hard.annulus_volume_eight hf hh
    (show 0 ≤ 80 * dist p q by positivity)).trans_eq (by ring)

end ParticleReview.Location
