module

public import ParticleConullNative
public import ParticleConullStopScalar

/-! # Joint native law at several uncapped first strict stops

Each stopping payoff is positive. Report marks can be signed. Only
deterministic crossing times enter the covariance and the horizon does
not limit the search for any payoff stop. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Conull
variable {d a : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
    [MeasurableSpace E] {P : Presentation S E} {H : ℝ}

inductive Stopped (P : Presentation S E) (H : ℝ)
  | fixed (q : TargetReport E H) (hq : P.Supported q)
  | stopped (g : Payoff P) {δ : ℝ} (hδ : 0 < δ) (t : ClockInterval H)
      (ht : 0 < (t : ℝ)) (heq : g.gapCentre δ t = 0)
      (f : E → ℝ) (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C)

namespace Stopped

def comparison : Stopped P H → TargetReport E H
  | .fixed q _ => q
  | .stopped _ _ t _ _ f hf bf => ⟨.total,t,f,hf,bf,fun _ h => nomatch h⟩

def observed : Stopped P H → (n : ℕ) → Presentation.TargetNoise M E n → ℝ
  | .fixed q _ => P.targetStatistic q
  | .stopped g (δ := δ) _ _ _ _ f _ _ => g.observed δ f

def lift : Stopped P H → StoppedReport M H
  | .fixed q _ => .fixed (P.supportedLift q)
  | .stopped g hδ t ht heq f hf bf =>
    .stopped g.lift hδ t ht ((g.gapCentre_eq _ _).symm.trans heq)
      (f ∘ P.encode) (hf.comp P.measurable_encode) ⟨bf.choose,fun _ => bf.choose_spec _⟩

variable (q : Stopped P H)

theorem supported : P.Supported q.comparison := by
  cases q with
  | fixed _ hq => exact hq
  | stopped => intro h; contradiction

theorem comparison_eq : q.lift.comparison = P.supportedLift q.comparison := by
  cases q <;> rfl

theorem measurable_observed (n) : Measurable (q.observed n) := by
  cases q with
  | fixed => exact P.measurable_targetStatistic _ _
  | stopped g _ _ _ _ _ hf _ => exact g.measurable_observed _ hf _

theorem observed_inputs_ae [MeasurableEq E] (hrev : S.Reversible) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, q.observed n (P.inputs n ω) = q.lift.observed S n ω := by
  cases q with
  | fixed q hq =>
    filter_upwards [P.targetStatistic_supported_ae (H := H) hrev n] with ω hω
    exact hω q hq
  | stopped g hδ _ _ _ f _ _ => exact g.observed_inputs_ae hrev hδ f n

end Stopped

theorem jointStopped [MeasurableEq E] (P : Presentation S E) (hrev : S.Reversible)
    {π : Measure E} {z : E → ℝ} {K : Fin M.T → Kernel E E} (h : P.Realizes π z K)
    (hH : 0 ≤ H) (Q : Fin a → Stopped P H) :
    JointLimit P.targetLaw (fun i => (Q i).observed)
      (fun i => P.targetCentre (Q i).comparison)
      (P.targetReportCov K (fun i => (Q i).comparison)) := by
  let F := fun i => (Q i).lift
  have ht : (fun i => P.targetCentre (Q i).comparison) =
      fun i => target M (F i).comparison := by
    funext i
    rw [P.targetCentre_supported _ (Q i).supported, ← (Q i).comparison_eq]
  have hc : P.targetReportCov K (fun i => (Q i).comparison) =
      reportCov S (fun i => (F i).comparison) := by
    rw [P.supportedReportCov_eq hrev h _ (fun i => (Q i).supported)]
    exact congrArg (reportCov S) (funext fun i => (Q i).comparison_eq.symm)
  rw [ht,hc]
  apply P.joint_of_inputs (X := fun i => (F i).observed S) _
    (fun i => (Q i).measurable_observed)
  · intro n
    exact ae_all_iff.mpr fun i => (Q i).observed_inputs_ae hrev n
  · obtain ⟨hs,hw,hm,hscale⟩ := jointStoppedCLT S hrev hH F
    exact ⟨hs,hw,hm.mixed,hscale.memLp,hscale.bias,hscale.covariance⟩

end ParticleReview.Conull
