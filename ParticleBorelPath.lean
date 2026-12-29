module

public import ParticlePathLaw
public import ParticleLevelModulus
public import ParticleScheduledRule
public import ParticleAdaptiveCutRaw
public import ParticleAdaptiveCutBound

/-! # G5.32 for scheduled records and strict cuts of bounded Borel marks

Use the fixed-rule identity for the finite-jump expansion. All moment
and modulus estimates below use the original scheduled histories. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter NestedSampling
namespace ParticleReview
variable {d a : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}
    (F : Fin a → RecordCutTest d)

def scheduledRecordCut (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (i : Fin a) : ℝ :=
  S.centeredRecord n ω t ((F i).test M t)

def scheduledRecordCov (s : ℝ) (i : Fin a) (t : ℝ) (j : Fin a) : ℝ :=
  refreshXiCov M S.moves s ((F i).test M s) t ((F j).test M t)

theorem scheduledRecordInput (hrev : S.Reversible) (hH : 0 ≤ H) :
    PathInput M H (scheduledRecordCut S F) := by
  let R := AdaptiveRule.fixed S
  have he : R.recordCutValue F = scheduledRecordCut S F := AdaptiveRule.fixed_recordCutValue S F
  refine ⟨hH,?_,?_,?_,?_⟩
  · rw [← he]
    exact R.finiteJumpExpansion_recordCut F hH
  · rw [← he]
    exact fun n ω t ht i => R.continuousWithinAt_recordCutValue F n ω i t ht.1
  · rw [← he]
    exact fun n => R.recordCut_raw_bound F n H
  · intro i ε hε
    by_cases h : (F i).moving
    · simp only [scheduledRecordCut,RecordCutTest.test,h,ite_true]
      exact S.movingCut_timeModulus_lpNorm hrev hH (F i).measurable (F i).bounded.choose_spec hε
    · simp only [scheduledRecordCut,RecordCutTest.test,ite_eq_right h]
      filter_upwards [S.fixedRecord_timeModulus_lpNorm hrev hH (F i).measurable (F i).bounded hε]
        with δ hδ
      exact Eventually.of_forall (hδ ·)

theorem scheduledRecordBounds (hrev : S.Reversible) (hH : 0 ≤ H) :
    CoordinateBounds M H (scheduledRecordCut S F) := by
  intro i p hp
  by_cases hm : (F i).moving
  · have h := scheduledRecordInput S F hrev hH
    obtain ⟨K,hK⟩ := movingCut_envelope S hrev hH (F i).measurable (F i).bounded.choose_spec p hp
    refine ⟨K, ?_⟩
    intro n X
    obtain ⟨Z,hi,hb,hd⟩ := hK n
    have hX := measurable_supError_of_right (e := fun ω t => scheduledRecordCut S F n ω t i) hH
      (fun t ht => h.measurable_value n t ht i)
      (fun ω t ht => h.right n ω t ht i)
      (fun ω => ⟨_,fun t ht => (h.bound n i).choose_spec ω ⟨t,ht⟩⟩)
    have hu (ω) : ‖X ω‖ ≤ Z ω := by
      let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
      rw [Real.norm_of_nonneg (show 0 ≤ X ω from Real.iSup_nonneg fun _ => abs_nonneg _)]
      apply ciSup_le
      intro t
      simp only [scheduledRecordCut,RecordCutTest.test,hm,ite_true]
      exact hd ω t (r t) ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.2.1)⟩
    exact ⟨hi.mono' hX.aestronglyMeasurable (ae_of_all _ hu),(lpNorm_mono_real hi hu).trans hb⟩
  · simp only [scheduledRecordCut,RecordCutTest.test,ite_eq_right hm]
    obtain ⟨_,_,h⟩ := S.centeredRecord_sup_moment hrev p hp hH
    exact ⟨_,fun n => h n (F i).measurable (F i).bounded.choose_spec⟩

/-- Mixed records and moving cuts without continuity, a word-span hypothesis
or a requirement that the user include a unit coordinate. -/
theorem scheduledRecordCutPathCLT (hrev : S.Reversible) (hH : 0 ≤ H) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      ScheduledPathCLT M H (scheduledRecordCut S F) (scheduledRecordCov S F) Q :=
  (scheduledRecordInput S F hrev hH).of_reports (scheduledRecordBounds S F hrev hH)
    S hrev hH (fun t i => Report.record t ((F i).test M t) ((F i).test_measurable M t)
      ((F i).test_bounded M t))
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)

end ParticleReview
