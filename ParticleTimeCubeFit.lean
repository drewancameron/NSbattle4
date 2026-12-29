module

public import ParticleTimeCubeContraction
public import ParticleTimeUniformCube
public import ParticleTimeGaussianLift

/-! # Compact approximation of the fitted law by cube laws

Use the same mass and centring in the cube and rank projections. The
whole-line comparison of rank tails gives a common bound for the fitted
tails at all log peak coefficients, Gaussian coefficients and thresholds.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Filter Set

namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ} (M : Model d)

/-- Replace the rank draw in the fitted law by the grid on a finite
cube. The Gaussian coordinate remains independent and standard normal. -/
def cubeFitLaw {j : ℕ} (ν : ProbabilityMeasure (Fin (meshSize j) → Icc (0:ℝ) 1))
    (u : Ioi (0:ℝ)) (v w : ℝ) : ProbabilityMeasure ℝ :=
  let p := peakExponent M
  let X := meshCubeGrid p (meshWidth j) (meshSize j) u.val
  let F := fun q : (Fin (meshSize j) → Icc (0:ℝ) 1) × ℝ =>
    Real.exp v * (X q.1 - u.val^p / (p+1)) + w * q.2
  have hX : Measurable X := (meshCubeGrid_continuous ..).measurable
  have hF : Measurable F :=
    (((hX.comp measurable_fst).sub_const _).const_mul _).add (measurable_snd.const_mul _)
  ⟨((ν : Measure _).prod (gaussianReal 0 1)).map F,
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance⟩

/-- A bound on the entire rank tail at a single mass transfers with
no loss. No density bound or positivity of the Gaussian scale is needed. -/
theorem cube_fit_bound {j : ℕ} (ν : ProbabilityMeasure (Fin (meshSize j) → Icc (0:ℝ) 1))
    (u : Ioi (0:ℝ)) {ε : ℝ}
    (h : ∀ t : ℝ, |(ν : Measure _).real {z | t < meshCubeGrid (peakExponent M)
        (meshWidth j) (meshSize j) u.val z} - (rankLaw M u).real (Ioi t)| ≤ ε)
    (v w y : ℝ) :
    |(cubeFitLaw M ν u v w : Measure ℝ).real (Ioi y) -
      (meshFitLaw M (Real.log u.val,v,w) : Measure ℝ).real (Ioi y)| ≤ ε := by
  rw [meshFitLaw_log]
  exact affine_tail_contraction (gaussianReal 0 1) (P := (ν : Measure _)) (Q := rankLaw M u)
    (meshCubeGrid_continuous (peakExponent M) (meshWidth j) (meshSize j) u.val).measurable
    measurable_id h (Real.exp_pos v) (u.val^peakExponent M / (peakExponent M + 1)) w y

/-- For each compact set of positive masses, one refinement threshold
works for all three real arguments of the two fitted tails. -/
theorem cube_fit_tails (x : Point d) (hx : M.V x = 0) (hdim : 4*M.b ≤ (d:ℝ))
    (ν : ∀ j : ℕ, ProbabilityMeasure (Fin (meshSize j) → Icc (0:ℝ) 1))
    (hν : ∀ j, MeshGridMoments M x (peakExponent M) (meshWidth j) (ν j))
    (K : Set (Ioi (0:ℝ))) (hK : IsCompact K) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ u ∈ K, ∀ v w y : ℝ,
      |(cubeFitLaw M (ν j) u v w : Measure ℝ).real (Ioi y) -
        (meshFitLaw M (Real.log u.val,v,w) : Measure ℝ).real (Ioi y)| < ε := by
  filter_upwards [cube_tails M x hx hdim ν hν K hK _ (half_pos he)] with j hj u hu v w y
  exact (cube_fit_bound M (ν j) u (fun t => (hj u hu t).le) v w y).trans_lt (half_lt_self he)

end ParticleReview.Shrinking.TimeClosure
