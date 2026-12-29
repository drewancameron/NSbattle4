module

public import ParticleAdaptiveOracle
import EvidenceLikelihoodVariance
import Mathlib.Probability.Moments.Variance

/-! # Target A. Strict positivity of the deterministic survivor covariance

The strict mass cut of G2T.2 is open and contains a minimizer. The prior
charges all nonempty open sets. Consequently a linear projection with zero
variance on the cut must be constant on a neighbourhood of the minimizer.
This also applies at time zero, using only the prior second moment. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Matrix Filter Set
open scoped Topology ENNReal
namespace ParticleReview
variable {d : ℕ} (M : Model d)

private theorem trimmedLaw_coord_memLp (s : ℝ) (i : Fin d) :
    MemLp (fun x : Point d => x i) 2 (trimmedLaw M s) := by
  have hi : MemLp (fun x : Point d => x i) 2 M.prior := by
    apply (memLp_two_iff_integrable_sq
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).aestronglyMeasurable).mpr
    simpa only [sq] using oraclePrior_product M i i
  exact (hi.restrict _).smul_measure ENNReal.ofReal_ne_top

private theorem oracleCov_quadratic {s : ℝ} (hs : 0 ≤ s) (a : Fin d → ℝ) :
    a ⬝ᵥ oracleCov M s *ᵥ a =
      variance (fun x : Point d => ∑ i, a i * x i) (trimmedLaw M s) := by
  let := trimmedLaw_probability M hs
  rw [variance_fun_sum (fun i => (trimmedLaw_coord_memLp M s i).const_mul (a i))]
  simp only [dotProduct, mulVec, oracleCov, Matrix.of_apply, covariance_const_mul_left,
    covariance_const_mul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [covariance_eq_sub (trimmedLaw_coord_memLp M s i) (trimmedLaw_coord_memLp M s j)]
  simp only [integral_trimmedLaw, Pi.mul_apply]
  ring

private theorem projection_zero_of_constant (s : ℝ) (a : Fin d → ℝ) {b : ℝ}
    (h : ∀ᵐ x ∂trimmedLaw M s, ∑ i, a i * x i = b) : a = 0 := by
  let U := {x | M.mass x < r s}
  have ho : IsOpen U := isOpen_lt M.continuous_mass continuous_const
  have hr : 0 < r s := Real.exp_pos _
  have he : (fun x : Point d => ∑ i, a i * x i) =ᵐ[M.prior.restrict U] fun _ => b :=
    (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr (inv_pos.mpr hr)).ne').mp h
  have hc : Continuous (fun x : Point d => ∑ i, a i * x i) :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i)
  have hu := Measure.eqOn_open_of_ae_eq he ho hc.continuousOn continuousOn_const
  obtain ⟨m, hm⟩ := M.minimum_zero
  have hmU : m ∈ U := ((M.mass_eq_zero_iff m).mpr hm).trans_lt hr
  let v : Point d := WithLp.toLp 2 a
  have ht : Tendsto (fun t : ℝ => m + t • v) (𝓝[>] 0) (𝓝 m) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous (fun t : ℝ => m + t • v) by fun_prop).tendsto 0
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht0, htm⟩ := (hp.and (ht.eventually (ho.eventually_mem hmU))).exists
  have heq : a ⬝ᵥ (m.ofLp + t • a) = a ⬝ᵥ m.ofLp := (hu htm).trans (hu hmU).symm
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, add_eq_left] at heq
  exact dotProduct_self_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left ht0.ne')

/-- Every nonzero linear projection under the strict live law has positive
variance, including at the initial time. -/
theorem oracleCov_posDef {s : ℝ} (hs : 0 ≤ s) : (oracleCov M s).PosDef := by
  let := trimmedLaw_probability M hs
  refine posDef_iff_dotProduct_mulVec.mpr ⟨oracleCov_isHermitian M s, ?_⟩
  intro a ha
  rw [star_trivial, oracleCov_quadratic M hs]
  have ha2 : MemLp (fun x : Point d => ∑ i, a i * x i) 2 (trimmedLaw M s) :=
    memLp_finsetSum _ fun i _ => (trimmedLaw_coord_memLp M s i).const_mul _
  refine lt_of_le_of_ne (variance_nonneg _ _) fun he => ha ?_
  exact projection_zero_of_constant M s a (ae_eq_integral_of_variance_eq_zero ha2 he.symm)

end ParticleReview
