module

public import ParticleHardGate
public import ParticleHardMean

/-! # The average discrepancy of two hard ellipsoids

The off-diagonal proposal can have density at most C relative to the
square prior, with arbitrary holding probability. The bounding annulus
lives in a fixed displacement box, for every seed and every grid point. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace ParticleReview.Hard
open Gate CurvedRidge
open scoped Classical

def changeSet (p q : Shape) (a : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {b | ¬ (pass p (b-a) ↔ pass q (b-a))}

theorem measurable_changeSet (p q : Shape) (a : ℝ × ℝ) :
    MeasurableSet (changeSet p q a) := by
  have hm (p : Shape) : MeasurableSet {b | pass p (b-a)} :=
    (measurable_const.prodMk (measurable_id.sub measurable_const)) measurable_pass
  exact ((hm p).iff (hm q)).compl

theorem change_bound (p q : Shape) (a : ℝ × ℝ) :
    prior.real (changeSet p q a) ≤ 64 * dist p q := by
  let S := {x | |level p x - 1| ≤ 8 * dist p q}
  have hm : MeasurableSet S := measurableSet_le
    (continuous_abs.comp ((continuous_level p).sub continuous_const)).measurable measurable_const
  have h := prior_sub_box a hm
  rw [inter_comm] at h
  have hs : changeSet p q a ⊆ {b | b-a ∈ S ∧ b-a ∈ box} :=
    fun b hb => mismatch p q (b-a) hb
  refine (measureReal_mono hs).trans (h.trans ?_)
  exact (annulus_volume_eight (continuous_level p) (level_smul p)
    (show 0 ≤ 8 * dist p q by positivity)).trans_eq (by ring)

/-- The average can be computed as an actual probability, including
for kernels with mass exactly on the ellipsoid boundary. -/
theorem variation_eq (p q : Shape) (a : ℝ × ℝ) (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    (∫ b, |(ellipsoid.prob p a b : ℝ) - (ellipsoid.prob q a b : ℝ)| ∂μ) =
       μ.real (changeSet p q a) := by
  have he : (fun b => |(ellipsoid.prob p a b : ℝ) - (ellipsoid.prob q a b : ℝ)|) =
      (changeSet p q a).indicator (fun _ => (1:ℝ)) := by
    funext b
    by_cases hp : pass p (b-a) <;> by_cases hq : pass q (b-a) <;>
      simp [prob_eq,Set.indicator,changeSet,hp,hq]
  rw [he]
  exact integral_indicator_one (measurable_changeSet p q a)

theorem ellipsoid_averaged : Averaged ellipsoid (fun _ => prior) 64 := by
  intro p q a
  rw [variation_eq]
  exact change_bound p q a

/-- It suffices to dominate the moving part of the proposal on the square. -/
theorem averaged_of_density {R : (ℝ × ℝ) → Measure (ℝ × ℝ)}
    [∀ a, IsFiniteMeasure (R a)] {C : ℝ} (hc : 0 ≤ C)
    (hd : ∀ a V, MeasurableSet V → a ∉ V → (R a).real V ≤ C * prior.real V) :
    Averaged ellipsoid R (C * 64) := by
  intro p q a
  rw [variation_eq,mul_assoc]
  have ha : a ∉ changeSet p q a := by
    simp [changeSet,pass,box,level,form]
  exact (hd a _ (measurable_changeSet p q a) ha).trans
    (mul_le_mul_of_nonneg_left (change_bound p q a) hc)

end ParticleReview.Hard
