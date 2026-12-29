module

public import ParticleConullPathLevel
public import ParticleConullCovariance

/-! # Target covariance of strict level paths

Freeze each signed test at its own external level, then evolve it under
the ordered target kernels. Time, product survival, live mean and weighted
live mean can occur in any order, with arbitrary cross-covariances. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Conull

def TargetLevelTest.report {E : Type*} [MeasurableSpace E] (f : TargetLevelTest E)
    {H t : ℝ} (ht : t ∈ Ico 0 H) : TargetReport E H :=
  ⟨.threshold f.kind, ⟨t,ht.1,ht.2.le⟩, f.mark, f.measurable, f.bounded, fun _ _ => ht.2⟩

namespace Presentation
variable {d a : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*} [MeasurableSpace E]
    (P : Presentation S E) (F : Fin a → TargetLevelTest E) {B H : ℝ}
    {π : Measure E} {z : E → ℝ} {K : Fin M.T → Kernel E E}

def nativeLevelCurve (K : Fin M.T → Kernel E E) (t : ℝ) (f : TargetLevelTest E)
    (s : ℝ) : E → ℝ :=
  P.targetEvolution K s t (fun y =>
    if P.rank y < r t then
      if f.kind = 0 then -1 else if f.kind = 1 then r t
      else if f.kind = 2 then f.mark y - P.targetFluidMean t f.mark
      else r t * f.mark y
    else 0)

def nativeLevelCov (K : Fin M.T → Kernel E E) (s : ℝ) (i : Fin a) (t : ℝ) (j : Fin a) : ℝ :=
  P.targetDrivingCov s (P.nativeLevelCurve K s (F i)) t (P.nativeLevelCurve K t (F j))

theorem nativeLevelCov_eq (hrev : S.Reversible) (h : P.Realizes π z K)
    {s t : ℝ} (hs : s ∈ Ico 0 H) (ht : t ∈ Ico 0 H) (i j : Fin a) :
    P.nativeLevelCov F K s i t j = levelCov S (P.liftLevel ∘ F) s i t j := by
  obtain ⟨A,_,ha,hA⟩ := P.exists_stable hrev
  let q := (F i).report hs
  let q' := (F j).report ht
  exact P.targetDrivingCov_eq ha hs.1 ht.1
    (P.measurable_nativeCurve (P.realizes_markov h) q)
    (P.measurable_nativeCurve (P.realizes_markov h) q')
    (fun _ hu _ hx => P.nativeCurve_encode h hA q (by simp [q, TargetLevelTest.report]) hu hx)
    (fun _ hu _ hx => P.nativeCurve_encode h hA q' (by simp [q', TargetLevelTest.report]) hu hx)

variable [MeasurableEq E]

/-- The common Gaussian path law uses the target prior and target kernels.
The external level ranges through the entire closed interval [0,B]. -/
theorem nativeLevelPathCLT (hrev : S.Reversible) (h : P.Realizes π z K)
    (hB : 0 ≤ B) (hH : B < H) :
    ∃ Q : ProbabilityMeasure (LimitPaths B (Fin a)),
      PathLimit P.targetLaw B (P.targetLevelValue F H) (P.nativeLevelCov F K) Q := by
  obtain ⟨Q,hQ⟩ := P.targetLevelPathCLT F hrev hB hH
  exact ⟨Q, hQ.congr_cov fun s t i j => P.nativeLevelCov_eq F hrev h
    (H := H) ⟨s.2.1,s.2.2.trans_lt hH⟩ ⟨t.2.1,t.2.2.trans_lt hH⟩ i j⟩

theorem nativeLevel_bias_covariance (hrev : S.Reversible) (h : P.Realizes π z K)
    (hB : 0 ≤ B) (hH : B < H) :
    let X := fun n ζ t i => P.targetHitValue H t (F i).mark (F i).kind n ζ
    let D := fun t i => P.targetLevelCentre t (F i)
    ScaleLimits P.targetLaw B D (P.nativeLevelCov F K) X ∧
    ScaleLimits P.targetLaw B D (P.nativeLevelCov F K)
      (fun n ζ => polygon B (n+2) (X n ζ)) := by
  intro X D
  obtain ⟨Q,hQ⟩ := P.nativeLevelPathCLT F hrev h hB hH
  exact PathLimit.scale X D hQ (fun i => P.targetLevelCentre_lipschitz (F i))

end Presentation
end ParticleReview.Conull
