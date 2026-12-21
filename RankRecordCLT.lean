module

public import RankRows
public import RankMass
public import RefreshRecordPathCLT
public import RankRedraw

/-! # Record path CLT on a measurable target with preserved likelihood ranks

The rows use the original primitive noise. The initial cloud has law
`P.prior` independently of the event blocks, and the live updates and births
use the target likelihood and target draws by the identities in RankRows.
The test functions, record and deterministic centering below live on the target. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace NestedSampling.RankPresentation
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
  [MeasurableSpace E] (P : RankPresentation S E)

theorem centeredRecord_sup_moment (hrev : S.Reversible) (p : ℕ) (hp : 0 < p)
    {H : ℝ} (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) {g : E → ℝ}, Measurable g → ∀ {C : ℝ},
      (∀ y, |g y| ≤ C) →
      let X := supError H (fun ω t => P.centeredRecord n ω t g)
      MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ K*C := by
  obtain ⟨K,hK,h⟩ := S.centeredRecord_sup_moment hrev p hp hH
  refine ⟨K,hK,fun n g hg C hb => ?_⟩
  simp only [fun ω t => P.centeredRecord_eq n ω t hg]
  exact h n (hg.comp P.measurable_encode) (fun x => hb (P.encode x))

def fixedRecordPath (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : E → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ y, |f y| ≤ B)
    (ω : Noise M.toSamplerData n) : C(ClockInterval H, ℝ) :=
  S.fixedRecordPath n hH (hf.comp P.measurable_encode)
    ⟨bf.choose, fun x => bf.choose_spec (P.encode x)⟩ ω

theorem fixedRecordPath_apply (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : E → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ y, |f y| ≤ B)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
    P.fixedRecordPath n hH hf bf ω t = P.centeredRecord n ω t f :=
  (P.centeredRecord_eq n ω t hf).symm

/-- One continuous Gaussian law for each finite family of target records.
The covariance is evaluated on the lifted functions with the same ordered moves. -/
def RecordPathCLT {H : ℝ} (hH : 0 ≤ H) : Prop :=
  ∀ (a : ℕ) (g : Fin a → E → ℝ) (hg : ∀ i, Measurable (g i))
    (bg : ∀ i, ∃ B : ℝ, ∀ y, |g i y| ≤ B),
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        P.fixedRecordPath n hH (hg i) (bg i) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure =
          multivariateGaussian 0 (S.xiCovMatrix t (fun j => g (i j) ∘ P.encode))

theorem recordPath_clt (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H) : P.RecordPathCLT hH := by
  intro a g hg bg
  exact S.fixedRecordPath_clt_of_borel hrev hH (fun i => g i ∘ P.encode)
    (fun i => (hg i).comp P.measurable_encode)
    (fun i => ⟨(bg i).choose, fun x => (bg i).choose_spec (P.encode x)⟩)

/-- A planar prior supported on a line segment and a likelihood with a jump on
that segment. Every replacement uses a fixed number of attempted prior draws. -/
theorem lineJump_recordPath_clt (M : Model d) {H : ℝ} (hH : 0 ≤ H) :
    (lineJump M).RecordPathCLT hH :=
  (lineJump M).recordPath_clt (RefreshSchedule.seedFreeRedraw_reversible M) hH

end NestedSampling.RankPresentation
