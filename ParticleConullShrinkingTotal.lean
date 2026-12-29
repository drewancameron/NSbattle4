module

public import ParticleConullTransfer
public import ParticleShrinkingTotal

/-! # Uniform completed totals on the target law

The target uses exact deletion widths followed by the live remainder
after replacement. A single full-probability event identifies the entire
sequence with that of the smooth schedule on the encoded mark. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Conull.Presentation
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*} [MeasurableSpace E]
    (P : Presentation S E) {f : E → ℝ} {B ε : ℝ}

/-- Exact completed total at event k, with initialization at k = 0. -/
def gridTotal (f : E → ℝ) (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.range k, eventWeight n (i+1) * f (P.targetDeleted n ζ (i+1))) +
    remainingWeight n k * P.targetLiveMean n ζ k f

theorem targetTotalAt_grid (f : E → ℝ) (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ) :
    P.targetTotalAt (k / population n) f n ζ = P.gridTotal f n ζ k := by
  rw [targetTotalAt, completed_grid]
  rfl

theorem measurable_gridTotal (hf : Measurable f) (n k : ℕ) :
    Measurable (fun ζ => P.gridTotal f n ζ k) := by
  simp_rw [← P.targetTotalAt_grid]
  exact P.measurable_targetTotalAt _ hf _

theorem measurableSet_gridTotal_deviation (hf : Measurable f) (ε : ℝ) (n : ℕ) :
    MeasurableSet {ζ | ∃ k, ε ≤ |P.gridTotal f n ζ k - ∫ y, f y ∂P.prior|} := by
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun k => measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((P.measurable_gridTotal hf n k).sub_const _))

variable [MeasurableEq E]

theorem gridTotal_inputs_ae (hrev : S.Reversible) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ f k, P.gridTotal f n (P.inputs n ω) k =
      ParticleReview.gridTotal S (f ∘ P.encode) n ω k := by
  filter_upwards [P.observations_ae hrev n] with ω hω
  intro f k
  rw [← P.targetTotalAt_grid, hω.2.2.1, totalAt, completed_grid]
  rfl

theorem gridTotal_deviation_eq (hrev : S.Reversible) (hf : Measurable f) (ε : ℝ) (n : ℕ) :
    (P.targetLaw n).real {ζ | ∃ k, ε ≤ |P.gridTotal f n ζ k - ∫ y, f y ∂P.prior|} =
    (runLaw M.toSamplerData n).real {ω | ∃ k, ε ≤
      |ParticleReview.gridTotal S (f ∘ P.encode) n ω k - ∫ x, (f ∘ P.encode) x ∂M.prior|} := by
  have hi := P.measurePreserving_inputs n
  rw [← hi.map_eq, map_measureReal_apply hi.measurable
    (P.measurableSet_gridTotal_deviation hf ε n), prior,
    integral_map P.measurable_encode.aemeasurable hf.aestronglyMeasurable]
  apply measureReal_congr
  filter_upwards [P.gridTotal_inputs_ae hrev n] with ω hω
  simp only [mem_preimage, mem_ofPred_eq, hω, Function.comp_apply]

/-- Every fixed accuracy admits all polynomial probability bounds on one
event covering every finite completed index, including initialization. -/
theorem gridTotal_uniform_bound (hrev : S.Reversible) (hf : Measurable f)
    (bf : ∀ y, |f y| ≤ B) (hε : 0 < ε) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (P.targetLaw n).real {ζ | ∃ k, ε ≤ |P.gridTotal f n ζ k - ∫ y, f y ∂P.prior|} ≤
        C / Real.sqrt (population n)^p := by
  simp_rw [P.gridTotal_deviation_eq hrev hf]
  exact Shrinking.gridTotal_uniform_bound S hrev (hf.comp P.measurable_encode)
    (fun _ => bf _) hε p hp

theorem gridTotal_uniform_lln (hrev : S.Reversible) (hf : Measurable f)
    (bf : ∀ y, |f y| ≤ B) (hε : 0 < ε) :
    Tendsto (fun n => (P.targetLaw n).real {ζ | ∃ k, ε ≤
      |P.gridTotal f n ζ k - ∫ y, f y ∂P.prior|}) atTop (𝓝 0) := by
  simp_rw [P.gridTotal_deviation_eq hrev hf]
  exact Shrinking.gridTotal_uniform_lln S hrev (hf.comp P.measurable_encode) (fun _ => bf _) hε

end ParticleReview.Conull.Presentation
