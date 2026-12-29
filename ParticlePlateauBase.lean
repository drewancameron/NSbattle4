module

public import RankKernels

/-! # The finite prior and its persistent coordinate

States are ordered from highest payoff to lowest, with an arbitrary fixed
order inside each tie. The auxiliary variable belongs to the particle. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace ParticleReview.Plateau

abbrev U := Ico (0 : ℝ) 1

def uniform : Measure U := volume.comap Subtype.val

instance : IsProbabilityMeasure uniform := by
  constructor
  rw [uniform, ← Measure.Subtype.volume_def, Measure.Subtype.volume_univ measurableSet_Ico.nullMeasurableSet]
  simp

structure Weights (m : ℕ) where
  p : Fin m → ℝ
  pos : ∀ i, 0 < p i
  total : ∑ i, p i = 1

namespace Weights
variable {m : ℕ} (w : Weights m)

def left (i : Fin m) : ℝ := ∑ j ∈ Finset.univ.filter (· < i), w.p j

def rank (x : Fin m × U) : ℝ := w.left x.1 + w.p x.1 * x.2.val

def stateLaw : Measure (Fin m) :=
  Measure.sum fun i => ENNReal.ofReal (w.p i) • Measure.dirac i

instance : IsProbabilityMeasure w.stateLaw := by
  constructor
  simp only [stateLaw, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (w.pos i).le), w.total, ENNReal.ofReal_one]

def prior : Measure (Fin m × U) := w.stateLaw.prod uniform

instance : IsProbabilityMeasure w.prior := by unfold prior; infer_instance

end Weights
end ParticleReview.Plateau
