module

public import ParticleMenuChoice
public import ParticleMenuRecordCLT
public import ParticleMenuCutTotal

/-! # A common record process for adaptive rules tracking one oracle

The walk family, its covering constants and the positive envelope may vary
with the adaptive rule and the horizon. Tracking is required at almost every
time on this horizon. It has no specified rate. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory NestedSampling
open scoped Topology
namespace ParticleReview
variable {d a : ℕ} {M : Model d} {H : ℝ} {O : MenuOracle M}

namespace AdaptiveRule
def Follows (A : AdaptiveRule M) (O : MenuOracle M) : Prop :=
  ∀ H : ℝ, 0 ≤ H → ∃ (P : Type) (W : WalkFamily M P) (_E : A.Envelope H),
    A.Selects W H ∧ A.Tracks W O H

variable {A : AdaptiveRule M}

theorem Follows.moments (h : A.Follows O) (H : ℝ) (hH : 0 ≤ H) :
    A.RecordCutMoments H := by
  obtain ⟨_,W,E,hsel,_⟩ := h H hH
  exact A.menu_recordCut_moments W E hsel hH

theorem Follows.psd (h : A.Follows O) (hH : 0 ≤ H) (F : Fin a → RecordCutTest d)
    (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a) :
    (menuCutCovMatrix M F (menuXiCov M O) t i).PosSemidef := by
  obtain ⟨_,W,E,hsel,_⟩ := h H hH
  exact menuXiCovMatrix_posSemidef M O A W E hsel hH t
    (fun j => (F (i j)).test M (t j)) (fun j => (F (i j)).test_measurable M _)
    (fun j => (F (i j)).test_bounded M _)

theorem Follows.records (h : A.Follows O) (hH : 0 ≤ H) (F : Fin a → RecordCutTest d) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (A.recordCutPolygonPath F H) atTop id (runLaw M.toSamplerData)
        Q.toMeasure ∧ MenuCutEvaluations M F (menuXiCov M O) Q ∧ MemLp id 2 Q.toMeasure := by
  obtain ⟨_,W,E,hsel,ht⟩ := h H hH
  apply A.menu_recordCut_clt W E hsel hH F (menuXiCov M O)
  intro p t i
  exact A.menuCenteredRecord_vector_clt_of_local O W E hsel
    (fun hg _ bg => A.menuLocalDriftConvergence_of_borel W O E hsel ht hg bg) hH t
    (fun j => (F (i j)).test M (t j)) (fun j => (F (i j)).test_measurable M _)
    (fun j => (F (i j)).test_bounded M _)

/-- A witness excludes vacuity and gives a positive semidefinite covariance.
The initial and innovation covariances then determine the same law for
every rule tracking this oracle. -/
theorem Follows.common (h : A.Follows O) (hH : 0 ≤ H) (F : Fin a → RecordCutTest d) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      MenuCutEvaluations M F (menuXiCov M O) Q ∧ MemLp id 2 Q.toMeasure ∧
      ∀ R : AdaptiveRule M, R.Follows O →
        TendstoInDistribution (R.recordCutPolygonPath F H) atTop id (runLaw M.toSamplerData)
          Q.toMeasure := by
  obtain ⟨Q,_,hQ,h₂⟩ := h.records hH F
  refine ⟨Q,hQ,h₂,fun R hR => ?_⟩
  obtain ⟨P,hp,hP,_⟩ := hR.records hH F
  rwa [hQ.unique hP hH]

end AdaptiveRule

theorem Menu.Lift.Agrees.follows {E : Type*} [MeasurableSpace E] {ι : Type}
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {π : Measure E} {z : E → ℝ} {K : ι → Fin M.T → Kernel E E}
    {D : Menu.Lift M π z K} {C : Menu.Selector E ι} {i : ℝ → ι}
    (h : D.Agrees C i) (hi : Measurable i) : (D.rule C).Follows (D.oracle i hi) := by
  intro H _
  obtain ⟨E,hsel⟩ := D.rule_inputs C H
  exact ⟨ι,_,E,hsel,h.tracks hi H⟩

end ParticleReview
