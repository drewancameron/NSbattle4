module

public import LocalPhysicalDriftLimit
public import DifferentiableCutResidual
public import BorelShellDerivative

/-! # Local physical drift for a fixed bounded Borel test -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d : ℕ}

/-- G4.51 at almost every observation time for each deterministic bounded
Borel test. This is the local input for the integrated G4.60–63 estimates. -/
theorem localDriftConvergence_of_borel (M : Model d) (H : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    LocalDriftConvergence M H f := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_hasDerivAt_prior_cut M H hf hb] with s hs hd
  exact driftResidualIntegrand_tendsto_of_gridTraceResidual M hs hf hb
    (tendsto_lpNorm_gridTraceResidual_of_hasDerivAt M hs hf hb hd)

end NestedSampling
