module

public import ParticleConullPathMixed
public import ParticleConullPathNative

/-! # Joint path limits with native level and total covariances

Each side of a mixed covariance uses its own observation time and target
response. Only the level reports use the common later event cap. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Conull
variable {E : Type*} [MeasurableSpace E]

def TargetPathTest.report {H t : ℝ} (ht : t ∈ Ico 0 H) :
    TargetPathTest E → TargetReport E H
  | .level f => f.report ht
  | .total g hg bg => ⟨.total,⟨t,ht.1,ht.2.le⟩,g,hg,bg,fun _ _ => ht.2⟩

namespace Presentation
variable {d a : ℕ} {M : Model d} {S : RefreshSchedule M}
    (P : Presentation S E) (F : Fin a → TargetPathTest E) {B H : ℝ}
    {π : Measure E} {z : E → ℝ} {K : Fin M.T → Kernel E E}

def nativePathCurve (K : Fin M.T → Kernel E E) (t : ℝ) : TargetPathTest E → ℝ → E → ℝ
  | .level f => P.nativeLevelCurve K t f
  | .total g _ _ => P.targetTotalCurve K t g

def nativePathCov (K : Fin M.T → Kernel E E) (s : ℝ) (i : Fin a) (t : ℝ) (j : Fin a) : ℝ :=
  P.targetDrivingCov s (P.nativePathCurve K s (F i)) t (P.nativePathCurve K t (F j))

private theorem report_ne_record {t : ℝ} (ht : t ∈ Ico 0 H) (q : TargetPathTest E) :
    (q.report ht).kind ≠ .record := by
  cases q <;> simp [TargetPathTest.report, TargetLevelTest.report]

private theorem nativePathCurve_eq {t : ℝ} (ht : t ∈ Ico 0 H) (q : TargetPathTest E) :
    P.nativePathCurve K t q = P.nativeCurve K (q.report ht) := by
  cases q <;> rfl

private theorem liftedPathCurve_eq {t : ℝ} (ht : t ∈ Ico 0 H) (q : TargetPathTest E) :
    (P.liftPath q).curve S t = reportCurve S (P.lift (q.report ht)) := by
  cases q <;> rfl

theorem nativePathCov_eq (hrev : S.Reversible) (h : P.Realizes π z K)
    {s t : ℝ} (hs : s ∈ Ico 0 H) (ht : t ∈ Ico 0 H) (i j : Fin a) :
    P.nativePathCov F K s i t j = jointPathCov S (P.liftPath ∘ F) s i t j := by
  obtain ⟨A,_,ha,hA⟩ := P.exists_stable hrev
  simp only [nativePathCov, jointPathCov, Function.comp_apply,
    P.nativePathCurve_eq hs, P.nativePathCurve_eq ht, P.liftedPathCurve_eq hs,
    P.liftedPathCurve_eq ht]
  apply P.targetDrivingCov_eq ha hs.1 ht.1
    (P.measurable_nativeCurve (P.realizes_markov h) _)
    (P.measurable_nativeCurve (P.realizes_markov h) _)
  · intro u hu x hx
    have he : ((F i).report hs).time.val = s := by cases F i <;> rfl
    exact P.nativeCurve_encode h hA _ (report_ne_record hs (F i)) (he.symm ▸ hu) hx
  · intro u hu x hx
    have he : ((F j).report ht).time.val = t := by cases F j <;> rfl
    exact P.nativeCurve_encode h hA _ (report_ne_record ht (F j)) (he.symm ▸ hu) hx

variable [MeasurableEq E]

/-- The raw vector in J₁, its uniform polygon and all path moments have
a common Gaussian limit with target covariance, including all mixed slots. -/
theorem nativeJointPathCLT (hrev : S.Reversible) (h : P.Realizes π z K)
    (hB : 0 ≤ B) (hH : B < H) :
    ∃ Q : ProbabilityMeasure (LimitPaths B (Fin a)),
      PathLimit P.targetLaw B (P.targetPathValue F H) (P.nativePathCov F K) Q := by
  obtain ⟨Q,hQ⟩ := P.targetJointPathCLT F hrev hB hH
  exact ⟨Q, hQ.congr_cov fun s t i j => P.nativePathCov_eq F hrev h
    (H := H) ⟨s.2.1,s.2.2.trans_lt hH⟩ ⟨t.2.1,t.2.2.trans_lt hH⟩ i j⟩

theorem nativeJointPath_bias_covariance (hrev : S.Reversible) (h : P.Realizes π z K)
    (hB : 0 ≤ B) (hH : B < H) :
    let X := fun n ζ t i => P.targetPathObservation H n ζ t (F i)
    let D := fun t i => P.targetPathCentre t (F i)
    ScaleLimits P.targetLaw B D (P.nativePathCov F K) X ∧
    ScaleLimits P.targetLaw B D (P.nativePathCov F K)
      (fun n ζ => polygon B (n+2) (X n ζ)) := by
  intro X D
  obtain ⟨Q,hQ⟩ := P.nativeJointPathCLT F hrev h hB hH
  exact PathLimit.scale X D hQ (fun i => P.targetPathCentre_lipschitz (F i))

end Presentation
end ParticleReview.Conull
