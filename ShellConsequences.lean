module

public import ShellChartGluing
public import BackwardNoiseVector
public import InitialReduction

/-! # Consequences of the physical shell identity G2.21 for the joint CLT -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter

namespace NestedSampling
variable {d m l : ℕ}

/-- G2.19 and G2.21 with the physical Hausdorff definition of the trace. -/
theorem surface_unit_of_model (M : Model d) (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) :
    tau M a (fun _ => 1) = 1 := by
  obtain ⟨z, hz⟩ := M.minimum_zero
  exact (M.tau_eq_massAngularTrace hz ⟨a,ha⟩ _).trans (M.massAngularTrace_one hz _)

/-- Every regularity and convergence field of the physical ordered backward series. -/
theorem backwardRegular_of_model (M : Model d) (H : ℝ) : backwardRegular M H := by
  obtain ⟨z, hz⟩ := M.minimum_zero
  exact backwardRegular_of_tau_eq_massAngularTrace M hz (fun a f _ _ => M.tau_eq_massAngularTrace hz a f) H

/-- The full joint challenge at the singleton horizon, including both path laws,
path moments, companions and the joint evidence extension. -/
theorem generalJointCLT_zero (M : Model d) (F : Tests M m l) :
    JointCLTConclusion M F 0 :=
  (ProofPlan.generalJointCLT_zero_iff_surface_unit M F).mpr (surface_unit_of_model M)

/-- G2T.49–50 for every smooth model: finite lists of terminal-time backward tests of
the actual initialization and completed birth innovations, on their common row law. -/
theorem backwardNoise_vector_clt_of_model (M : Model d)
    {H : ℝ} (hH : 0 ≤ H) {p : ℕ} (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => backwardNoise M (t i) (f i) n ω))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (xiCovMatrix M t f)) := by
  obtain ⟨z, hz⟩ := M.minimum_zero
  exact backwardNoise_vector_clt M hz (fun a g _ _ => M.tau_eq_massAngularTrace hz a g) hH t f hf bf

end NestedSampling
