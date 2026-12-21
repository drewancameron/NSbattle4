module

public import BorelRecordCLT
public import FixedRecordPathCLT

/-! # Uniform path convergence of centered bounded Borel records (G4.68) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
namespace NestedSampling

/-- One continuous vector law realizes the Gaussian limits of all mixed
time-coordinate evaluations of the given finite list of bounded Borel tests. -/
theorem fixedRecordPath_clt_of_borel {d a : ℕ} (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (g : Fin a → Point d → ℝ) (hg : ∀ i, Measurable (g i))
    (bg : ∀ i, ∃ B : ℝ, ∀ x, |g i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        fixedRecordPath M n hH (hg i) (bg i) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure = multivariateGaussian 0 (xiCovMatrix M t (g ∘ i)) := by
  let L (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a) :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin p)) :=
    ⟨multivariateGaussian 0 (xiCovMatrix M t (g ∘ i)), inferInstance⟩
  obtain ⟨Q,hQ,he⟩ := exists_vectorPathLaw_of_coordinate_limits hH (runLaw M.toSamplerData)
    (fun n ω i => fixedRecordPath M n hH (hg i) (bg i) ω)
    (fun n i => measurable_fixedRecordPath M n hH (hg i) (bg i))
    (fun i => isTightMeasureSet_fixedRecordPath M hH (hg i) (bg i)) L
    (fun _ t i => centeredRecord_vector_clt_of_borel M hH t (g ∘ i)
      (fun j => hg (i j)) (fun j => bg (i j)))
  exact ⟨Q,hQ,fun p t i => congrArg Subtype.val (he p t i)⟩

end NestedSampling
