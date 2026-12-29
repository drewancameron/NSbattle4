module

public import ParticleReportTransfer
public import ParticlePayoffTransfer

/-! # T2. One law for stopped and deterministic reports

Each stopped entry may use its own positive payoff and tolerance. The mark
in its completed total may be signed. The horizon is only used to index
the deterministic comparison times and to cap any fixed threshold reports.
Strictly positive payoffs give finite first stops on every stream for δ > 0.
The random times select the totals and are excluded from the limit vector.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling
namespace ParticleReview
variable {d p : ℕ} {M : Model d} {H : ℝ}

/-- A capped threshold report, fixed record, deterministic total, or total
at the uncapped strict stop of a specified positive payoff. -/
inductive StoppedReport (M : Model d) (H : ℝ)
  | fixed (q : Report d H)
  | stopped (g : PositivePayoff d) {δ : ℝ} (hδ : 0 < δ) (t : ClockInterval H)
      (ht : 0 < (t:ℝ)) (heq : g.gapCentre M δ t = 0)
      (f : Point d → ℝ) (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C)

namespace StoppedReport

def comparison : StoppedReport M H → Report d H
  | .fixed q => q
  | .stopped _ _ t _ _ f hf bf => .total t f hf bf

def observed (S : RefreshSchedule M) : StoppedReport M H → (n : ℕ) → Noise M.toSamplerData n → ℝ
  | .fixed q => statistic S q
  | .stopped g hδ _ _ _ f _ _ => g.observed S hδ f

variable (S : RefreshSchedule M) (q : StoppedReport M H)

def scaled (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  Real.sqrt (population n) * (q.observed S n ω - target M q.comparison)

theorem measurable_scaled (n : ℕ) : Measurable (q.scaled S n) := by
  cases q with
  | fixed q =>
    have he : (StoppedReport.fixed q (M := M)).scaled S n = reportValue S q n :=
      funext fun ω => (reportValue_eq S q n ω).symm
    rw [he]
    exact measurable_reportValue S q n
  | stopped g hδ _ _ _ _ hf _ => exact g.measurable_scaled S hδ hf n

theorem substitution (hrev : S.Reversible) :
    RowL2 M (fun n ω => q.scaled S n ω - reportValue S q.comparison n ω) := by
  cases q with
  | fixed q =>
    simp only [scaled,observed,comparison,← reportValue_eq,sub_self]
    exact ⟨fun _ => memLp_const _,by simp⟩
  | stopped g hδ _ ht heq _ hf bf =>
    exact g.substitution S hrev hδ ht heq hf bf.choose_spec

theorem moments (hrev : S.Reversible) (p : ℕ) (hp : 0 < p) :
    ∃ K : ℝ, ∀ n, MemLp (q.scaled S n) p (runLaw M.toSamplerData n) ∧
      lpNorm (q.scaled S n) p (runLaw M.toSamplerData n) ≤ K := by
  cases q with
  | fixed q =>
    have he : (StoppedReport.fixed q (M := M)).scaled S = reportValue S q :=
      funext fun n => funext fun ω => (reportValue_eq S q n ω).symm
    rw [he]
    exact reportValue_moments S hrev q p hp
  | stopped g hδ _ _ _ _ hf bf => exact g.scaled_moments S hrev hδ hf bf.choose_spec p hp

end StoppedReport

/-- The limiting covariance uses the response at each deterministic crossing.
All mixed moments, scaled biases and actual scaled covariances are included. -/
theorem jointStoppedCLT (S : RefreshSchedule M) (hrev : S.Reversible) (hH : 0 ≤ H)
    (F : Fin p → StoppedReport M H) :
    let Q := fun i => (F i).comparison
    let X := fun n ω i => (F i).scaled S n ω
    let G := multivariateGaussian 0 (reportCov S Q)
    (reportCov S Q).PosSemidef ∧
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (X n ω)) atTop id (runLaw M.toSamplerData) G ∧
    ReportMoments M X (fun z i => z i) G ∧
    ReportScale M (fun n ω i => (F i).observed S n ω) (fun i => target M (Q i)) (reportCov S Q) :=
  jointCLT_of_rowL2 S hrev hH (fun i => (F i).comparison) (fun n ω i => (F i).observed S n ω)
    (fun n i => (F i).measurable_scaled S n) (fun i => (F i).substitution S hrev)
    (fun i => (F i).moments S hrev)

end ParticleReview
