module

public import ParticleConullCovariance
public import ParticleConullSupported

/-! # A single native Gaussian law including supported records

For ordinary records the support condition is imposed on the target.
Only their smooth representatives are masked at exceptional points. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Conull.Presentation
variable {d a : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
    [MeasurableSpace E] (P : Presentation S E) {π : Measure E} {z : E → ℝ}
    {K : Fin M.T → Kernel E E} {H : ℝ}

theorem supportedReportCov_eq (hrev : S.Reversible) (h : P.Realizes π z K)
    (Q : Fin a → TargetReport E H) (hQ : ∀ i, P.Supported (Q i)) :
    P.targetReportCov K Q = reportCov S (fun i => P.supportedLift (Q i)) := by
  obtain ⟨A,_,ha,hA⟩ := P.exists_stable hrev
  ext i j
  exact P.targetDrivingCov_eq ha (Q i).time.2.1 (Q j).time.2.1
    (P.measurable_nativeCurve (P.realizes_markov h) (Q i))
    (P.measurable_nativeCurve (P.realizes_markov h) (Q j))
    (fun _ hs _ hx => P.nativeCurve_supported h hA (Q i) (hQ i) hs hx)
    (fun _ hs _ hx => P.nativeCurve_supported h hA (Q j) (hQ j) hs hx)

theorem joint_of_inputs {X : Fin a → ∀ n, Noise M.toSamplerData n → ℝ}
    {Y : Fin a → ∀ n, TargetNoise M E n → ℝ}
    {m : Fin a → ℝ} {C : Matrix (Fin a) (Fin a) ℝ}
    (hl : JointLimit (runLaw M.toSamplerData) X m C)
    (hm : ∀ i n, Measurable (Y i n))
    (he : ∀ n, ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ i, Y i n (P.inputs n ω) = X i n ω) :
    JointLimit P.targetLaw Y m C := by
  apply hl.transfer
  intro n
  have hY : Measurable (fun ζ i => Y i n ζ) := Measurable.of_eval fun i => hm i n
  have hi := P.measurePreserving_inputs n
  have h : (fun ω i => Y i n (P.inputs n ω)) =ᵐ[runLaw M.toSamplerData n]
      fun ω i => X i n ω := (he n).mono fun _ h => funext h
  refine ⟨(hY.comp hi.measurable).aemeasurable.congr h,hY.aemeasurable,?_⟩
  rw [← hi.map_eq, Measure.map_map hY hi.measurable]
  exact Measure.map_congr h.symm

/-- The matrix uses only the target law, rank and kernels. The extra
support hypothesis applies solely to ordinary record coordinates. -/
theorem supportedJointCLT [MeasurableEq E] (hrev : S.Reversible) (h : P.Realizes π z K)
    (hH : 0 ≤ H) (Q : Fin a → TargetReport E H) (hQ : ∀ i, P.Supported (Q i)) :
    JointLimit P.targetLaw (fun i => P.targetStatistic (Q i)) (fun i => P.targetCentre (Q i))
      (P.targetReportCov K Q) := by
  rw [P.supportedReportCov_eq hrev h Q hQ,
    show (fun i => P.targetCentre (Q i)) = fun i => target M (P.supportedLift (Q i)) from
      funext fun i => P.targetCentre_supported (Q i) (hQ i)]
  apply P.joint_of_inputs (smoothJointLimit S hrev hH (fun i => P.supportedLift (Q i)))
    (fun i n => P.measurable_targetStatistic _ _)
  intro n
  filter_upwards [P.targetStatistic_supported_ae (H := H) hrev n] with ω he
  exact fun i => he (Q i) (hQ i)

end ParticleReview.Conull.Presentation
