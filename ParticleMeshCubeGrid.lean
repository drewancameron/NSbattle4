module

public import ParticleMeshGrid

/-! # The mesh grid as a continuous function on a cube

Write each strict total as minus the logarithm of a coordinate in the
unit interval, truncated below at `exp (-u)`. The truncation does not
change the grid, since each term already caps the ratio at one. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking

/-- The grid of `meshGrid` in exponential coordinates on the cube. The
exponent `p` is kept so that the arguments match `meshGrid`. -/
def meshCubeGrid (_p h : ℝ) (m : ℕ) (u : ℝ) (X : Fin m → Set.Icc (0:ℝ) 1) : ℝ :=
  ∑ i, h * (1 - min 1 (-Real.log (max (Real.exp (-u)) (X i).val) / u))

theorem meshCubeGrid_continuous (p h : ℝ) (m : ℕ) (u : ℝ) :
    Continuous (meshCubeGrid p h m u) := by
  change Continuous fun X : Fin m → Set.Icc (0:ℝ) 1 =>
    ∑ i, h * (1 - min 1 (-Real.log (max (Real.exp (-u)) (X i).val) / u))
  refine continuous_finsetSum _ fun i _ => ?_
  have hc : Continuous fun X : Fin m → Set.Icc (0:ℝ) 1 =>
      max (Real.exp (-u)) (X i).val :=
    continuous_const.max (continuous_subtype_val.comp (continuous_apply i))
  have hl : Continuous fun X : Fin m → Set.Icc (0:ℝ) 1 =>
      Real.log (max (Real.exp (-u)) (X i).val) :=
    hc.log fun X => (lt_max_of_lt_left (Real.exp_pos _)).ne'
  exact continuous_const.mul
    (continuous_const.sub (continuous_const.min (hl.neg.div_const u)))

theorem meshCubeGrid_eq (p h : ℝ) (m : ℕ) {u : ℝ} (hu : 0 < u) (Y : ℝ → ℝ)
    (X : Fin m → Set.Icc (0:ℝ) 1)
    (hx : ∀ i, (X i).val = Real.exp (-Y (meshLevel p h i.val))) :
    meshCubeGrid p h m u X = meshGrid p h m u Y := by
  rw [meshCubeGrid, meshGrid, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hx i, ← Real.exp_monotone.map_max, Real.log_exp, max_neg_neg, neg_neg,
    ← min_div_div_right hu.le, div_self hu.ne', ← min_assoc, min_self]

end ParticleReview.Shrinking
