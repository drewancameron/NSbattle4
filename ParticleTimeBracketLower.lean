module

public import ParticleTimeUniformCube
public import ParticleTimeBracketDefs

/-! # The row grid as a lower bound and monotone rank tails

The row grid never exceeds the actual rank moment, with no condition on the
current maximum. Extending the grid at the same width adds only nonnegative
terms, and a sufficiently long grid reaches the cap of the rounding bound.

The upper tail of the limiting rank law is weakly increasing in the mass.
The finite cubes are monotone pointwise and approximate both tails. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Filter Set Topology
namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ}

/-- The grid at the deterministic index is below the actual moment on
every stream. No bound on the scaled current maximum is assumed. -/
theorem rowGrid_le {d : ℕ} (M : Model d) {p : ℝ} (hp : 0 < p) (u : ℝ) (j n : ℕ)
    (ω : Noise M.toSamplerData n) :
    rowGrid M p u j n ω ≤ meshMoment M p n ω (meshIndex u n) := by
  have hh := meshWidth_pos j
  obtain ⟨c,hc⟩ := exists_nat_ge
    ((population n * currentMass M n ω (meshIndex u n))^p / meshWidth j)
  have hq : (population n * currentMass M n ω (meshIndex u n))^p
      ≤ ((meshSize j + c : ℕ):ℝ) * meshWidth j := by
    rw [div_le_iff₀ hh] at hc
    refine hc.trans (mul_le_mul_of_nonneg_right ?_ hh.le)
    exact_mod_cast Nat.le_add_left c (meshSize j)
  refine le_trans ?_ (meshGrid_error M hp hh.le (meshSize j + c) n ω (meshIndex u n) hq).1
  unfold rowGrid meshGrid
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.le_add_right _ _)) fun i _ _ => ?_
  exact mul_nonneg hh.le (sub_nonneg.mpr (min_le_left _ _))

/-- The upper tail of the limiting rank law is weakly increasing in the
mass at every real threshold. -/
theorem rank_tail_mono {d : ℕ} (M : Model d) (hdim : 4*M.b ≤ (d:ℝ)) (y : ℝ) :
    Monotone (fun u => (rankLaw M u).real (Ioi y)) := by
  intro a b hab
  obtain ⟨x,hx⟩ := M.minimum_zero
  choose ν hν using fun j =>
    meshGridMoments_exists M hx (peakExponent_pos M) (meshWidth_pos j) (meshSize j)
  have hK : IsCompact ({a,b} : Set (Ioi (0:ℝ))) :=
    ((Set.finite_singleton b).insert a).isCompact
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨j,hj⟩ := (cube_tails M x hx hdim ν hν _ hK (ε/2) (half_pos he)).exists
  have h₁ := hj a (by simp) y
  have h₂ := hj b (by simp) y
  have hm : (ν j : Measure _).real {w | y < meshCubeGrid (peakExponent M)
        (meshWidth j) (meshSize j) a.val w} ≤
      (ν j : Measure _).real {w | y < meshCubeGrid (peakExponent M)
        (meshWidth j) (meshSize j) b.val w} :=
    measureReal_mono fun w hw =>
      lt_of_lt_of_le hw (cube_grid_mono _ (meshWidth_pos j).le _ w a.property hab)
  rw [abs_lt] at h₁ h₂
  change (rankLaw M a).real (Ioi y) ≤ (rankLaw M b).real (Ioi y) + ε
  linarith only [h₁.1,h₂.2,hm]

end ParticleReview.Shrinking.TimeClosure
