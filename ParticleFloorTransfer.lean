module

public import ParticleFloorBounds
public import ParticleAdaptiveLocalization
import all ParticleAdaptiveCutMoments
import all ObservationSupMoments
import all ParticleAdaptiveRawPath

/-! # From row moment bounds to raw report and path moments

The limiting covariance uses the deterministic raw oracle. For reports
we use uniform integrability with the weak limit. For paths we control
the supremum on the activation event by the fourth moments. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview
variable {d a : ℕ} {M : Model d} {H κ : ℝ}
    {Q : ProbabilityMeasure (LimitPaths H (Fin a))}

structure AdaptiveRule.RawReportCLT (S : AdaptiveRule M) (κ : ℝ)
    (F : Fin a → AdaptiveReport d H) (Q : ProbabilityMeasure (LimitPaths H (Fin a))) : Prop
    extends S.ReportWeak F Q where
  moments : ReportMoments M (fun n ω i => S.reportValue (F i) n ω)
    (AdaptiveReport.evaluation F) Q.toMeasure
  scale : ReportScale M (fun n ω i => S.reportStatistic (F i) n ω)
    (fun i => (F i).centre M) (fun i j => (F i).rawCov M κ (F j))

theorem AdaptiveRule.ReportWeak.with_moments {S : AdaptiveRule M}
    {F : Fin a → AdaptiveReport d H} (h : S.ReportWeak F Q)
    (hL : RawReportLaw M κ F Q) (hb : S.FloorMoments H) :
    S.RawReportCLT κ F Q := by
  have hm := reportMoments_of_clt h.joint (fun n i => S.measurable_reportValue (F i) n)
    (fun i => hb.report (F i))
  exact ⟨h,hm,reportScale_of_moments (M := M)
    (fun n ω i => S.reportStatistic (F i) n ω) (fun i => (F i).centre M)
    (AdaptiveReport.evaluation F) _ hm hL.mean hL.second⟩

theorem rawOracleGaussianReportLaw_with_moments (M : Model d) (hκ : 0 < κ)
    (hH : 0 ≤ H) (F : Fin a → AdaptiveReport d H) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      RawReportLaw M κ F Q ∧ (rawOracleRule M κ).RawReportCLT κ F Q := by
  obtain ⟨Q,hL,h⟩ := commonRawGaussianReportLaw M hκ hH F
  exact ⟨Q,hL,(h _ (.inr rfl)).with_moments hL (rawOracle_floorMoments M hκ hH)⟩

theorem commonRawGaussianReportLaw_of_moments (M : Model d) (hκ : 0 < κ)
    (hH : 0 ≤ H) (hb : (rawRule M κ).FloorMoments H) (F : Fin a → AdaptiveReport d H) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      RawReportLaw M κ F Q ∧ ∀ S : AdaptiveRule M, S = rawRule M κ ∨ S = rawOracleRule M κ →
        S.RawReportCLT κ F Q := by
  obtain ⟨Q,hL,h⟩ := commonRawGaussianReportLaw M hκ hH F
  refine ⟨Q,hL,fun S hS => (h S hS).with_moments hL ?_⟩
  rcases hS with rfl | rfl
  · exact hb
  · exact rawOracle_floorMoments M hκ hH

namespace AdaptiveRule

structure RawPhysicalPathCLT (A : AdaptiveRule M) (κ : ℝ)
    (F : Fin a → PhysicalTest d) (Q : ProbabilityMeasure (LimitPaths H (Fin a))) : Prop
    extends A.PhysicalPathWeak F Q where
  rawMoments : ProjectedPathMoments H (runLaw M.toSamplerData) (A.physicalValue F) Q
    (fun s i t j => rawPhysicalCov M κ s (F i) t (F j))
  polygonMoments : ProjectedPathMoments H (runLaw M.toSamplerData) (A.physicalPolygon F H) Q
    (fun s i t j => rawPhysicalCov M κ s (F i) t (F j))

private theorem agreement_gap {A S : AdaptiveRule M} {B : ∀ n, Set (Noise M.toSamplerData n)}
    (F : Fin a → PhysicalTest d) (hH : 0 ≤ H)
    (hm : ∀ n, MeasurableSet (B n))
    (ht : Tendsto (fun n => (runLaw M.toSamplerData n).real (B n)) atTop (𝓝 0))
    (he : ∀ n ω, ω ∉ B n → ∀ t ∈ Icc 0 H, A.physicalValue F n ω t = S.physicalValue F n ω t)
    (ha : A.FloorMoments H) {c C κ : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ) :
    ∃ E : (n : ℕ) → Noise M.toSamplerData n → ℝ,
      (∀ n, Measurable (E n)) ∧ RowL2 M E ∧
      ∀ n ω (t : ClockInterval H), ‖A.physicalValue F n ω t - S.physicalValue F n ω t‖ ≤ E n ω := by
  let X := fun n ω => pathSup H (A.physicalValue F n ω)
  let Y := fun n ω => pathSup H (S.physicalValue F n ω)
  let E := fun n => (B n).indicator (X n + Y n)
  obtain ⟨U,hU⟩ := ha.physical F 4 (by decide)
  obtain ⟨V,hV⟩ := S.physical_pathSup_moment_order κ hc hcC hS F hH 4 (by decide)
  have hi n : MemLp (E n) 4 (runLaw M.toSamplerData n) :=
    (show MemLp (X n + Y n) 4 _ from
      ((hU n).1.add (hV n).1)).indicator (hm n).nullMeasurableSet
  have hb n : lpNorm (E n) 4 (runLaw M.toSamplerData n) ≤ U + V := by
    have hu : MemLp (X n) 4 (runLaw M.toSamplerData n) := (hU n).1
    have hv : MemLp (Y n) 4 (runLaw M.toSamplerData n) := (hV n).1
    have hm (ω) : ‖E n ω‖ ≤ (X n + Y n) ω := by
      have hx : 0 ≤ X n ω := Real.iSup_nonneg fun _ => norm_nonneg _
      have hy : 0 ≤ Y n ω := Real.iSup_nonneg fun _ => norm_nonneg _
      by_cases h : ω ∈ B n
      · rw [show E n ω = X n ω + Y n ω from indicator_of_mem h _,Pi.add_apply,
          Real.norm_of_nonneg (add_nonneg hx hy)]
      · rw [show E n ω = 0 from indicator_of_notMem h _,norm_zero]
        exact add_nonneg hx hy
    exact (lpNorm_mono_real (hu.add hv) hm).trans
      ((lpNorm_add_le hu (by norm_num)).trans (add_le_add (hU n).2.1 (hV n).2.1))
  refine ⟨E,fun n => ((A.measurable_physical_pathSup F hH n).add
    (S.measurable_physical_pathSup F hH n)).indicator (hm n),
    ⟨fun n => (hi n).mono_exponent (by norm_num),adaptiveLocalization M E hi hb ?_⟩,?_⟩
  · intro ε hε
    refine ⟨fun _ _ => 0,fun _ => memLp_const _,Eventually.of_forall fun _ => by simp [hε.le],?_⟩
    apply squeeze_zero (fun _ => measureReal_nonneg) _ ht
    intro n
    refine measureReal_mono ?_
    intro ω hω
    by_contra hn
    simp [E,hn] at hω
  · intro n ω t
    by_cases h : ω ∈ B n
    · rw [show E n ω = X n ω + Y n ω from indicator_of_mem h _]
      exact (norm_sub_le _ _).trans (add_le_add
        (le_ciSup ((A.finiteJumpExpansion_physical F hH n).bounded ω) t)
        (le_ciSup ((S.finiteJumpExpansion_physical F hH n).bounded ω) t))
    · rw [he n ω h t t.2,sub_self,norm_zero]
      exact (indicator_of_notMem h _).symm.le

private theorem raw_sup_integral (S : AdaptiveRule M) (ha : S.FloorMoments H) (F : Fin a → PhysicalTest d) (p : ℕ) :
    let X := fun n ω => pathSup H (S.physicalValue F n ω)
    let Y := fun n ω => pathSup H (S.physicalPolygon F H n ω)
    ∃ B : ℝ, ∀ n,
      (Integrable (fun ω => X n ω ^ p) (runLaw M.toSamplerData n) ∧
        (∫ ω, X n ω ^ p ∂runLaw M.toSamplerData n) ≤ B) ∧
      (Integrable (fun ω => Y n ω ^ p) (runLaw M.toSamplerData n) ∧
        (∫ ω, Y n ω ^ p ∂runLaw M.toSamplerData n) ≤ B) := by
  intro X Y
  rcases p.eq_zero_or_pos with rfl | hp
  · exact ⟨1, fun n => by simp⟩
  obtain ⟨B,hB⟩ := ha.physical F p hp
  refine ⟨B ^ p, fun n => ?_⟩
  obtain ⟨hm,hx,hm',hy⟩ := hB n
  exact ⟨integral_nonneg_pow_bound hp (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hm hx,
    integral_nonneg_pow_bound hp (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hm' hy⟩

private theorem raw_path {c C : ℝ} (S A : AdaptiveRule M) (κ : ℝ) (hc : 0 < c)
    (hcC : c ≤ C) (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
    (hH : 0 ≤ H) (F : Fin a → PhysicalTest d)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (hL : RawPhysicalEvaluations M κ F (Q.map (physicalProjection F)))
    (hQ : S.RecordCutConvergence (fun i => (F i).basis) Q)
    (ha : A.FloorMoments H)
    {B : ∀ n, Set (Noise M.toSamplerData n)} (hmB : ∀ n, MeasurableSet (B n))
    (htB : Tendsto (fun n => (runLaw M.toSamplerData n).real (B n)) atTop (𝓝 0))
    (he : ∀ n ω, ω ∉ B n → ∀ t ∈ Icc 0 H, A.physicalValue F n ω t = S.physicalValue F n ω t) :
    A.RawPhysicalPathCLT κ F (Q.map (physicalProjection F)) := by
  let μ := runLaw M.toSamplerData
  let G := fun i => (F i).basis
  let g := physicalProjection (H := H) F
  let ν := Q.map g
  let X := fun n ω => g (S.recordCutPolygonPath G H n ω)
  let K := fun s i t j => rawPhysicalCov M κ s (F i) t (F j)
  have hg : Continuous g := continuous_physicalProjection F
  have hX : TendstoInDistribution X atTop g μ Q.toMeasure := hQ.polygon.continuous_comp hg
  have hx : TendstoInDistribution X atTop id μ ν.toMeasure := by
    refine ⟨hX.forall_aemeasurable,measurable_id.aemeasurable,?_⟩
    simpa only [ν,Measure.map_id,ProbabilityMeasure.toMeasure_map] using hX.tendsto
  have hm n : Measurable (X n) := hg.measurable.comp (S.measurable_recordCutPolygonPath G H n)
  obtain ⟨D,hmD,hD,hdD⟩ := S.physicalProjection_error κ hc hcC hS F hH
  obtain ⟨R,hmR,hR,hdR⟩ := agreement_gap F hH hmB htB he ha hc hcC hS
  let E := fun n ω => R n ω + D n ω
  have hmE n : Measurable (E n) := (hmR n).add (hmD n)
  obtain ⟨hi,ht⟩ := hR.add hD
  have hd n ω (t : ClockInterval H) : ‖A.physicalValue F n ω t - X n ω t‖ ≤ E n ω :=
    (norm_sub_le_norm_sub_add_norm_sub _ (S.physicalValue F n ω t) _).trans
      (add_le_add (hdR n ω t) (hdD n ω t))
  have hp : TendstoInDistribution (A.physicalPolygonPath F H) atTop id μ ν.toMeasure :=
    tendstoInDistribution_polygon_of_uniform_L2 hx hm
      (fun n t _ => A.measurable_physicalValue F n t) hmE hi ht hd
  have hr := A.raw_sup_integral ha F
  have hmp := A.measurable_physicalPolygonPath F H
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · refine ⟨A.physicalRawPath F hH,continuousDPath,fun _ => ae_of_all _ fun _ _ => rfl,
      ae_of_all _ (fun w t => by simp [continuousDPath,pathValue,t.2]),inferInstance,inferInstance,?_⟩
    exact tendstoInDistribution_DPath_of_uniform_L2 hx (A.measurable_physicalRawPath F hH) hi ht hd
  · exact ⟨A.physicalPolygonPath F H,id,fun _ => ae_of_all _ fun _ _ => rfl,
      ae_of_all _ (fun w t => by simp [pathValue,t.2]),inferInstance,inferInstance,hp⟩
  · exact projectedMoments_of_approximation hH μ ν K hL.mean hL.covariance (A.physicalValue F)
      (fun n => (A.finiteJumpExpansion_physical F hH n).measurable_value)
      (fun n => (A.finiteJumpExpansion_physical F hH n).bounded)
      (A.measurable_physical_pathSup F hH)
      (fun j => ⟨_,fun n => ((hr j).choose_spec n).1⟩) X hx hm E hmE hi ht hd
  · exact projectedMoments_of_approximation hH μ ν K hL.mean hL.covariance (A.physicalPolygon F H)
      (fun n t => ContinuousMap.measurable_iff_eval.mp (hmp n) t)
      (fun n ω => ⟨_,forall_mem_range.mpr (A.physicalPolygonPath F H n ω).norm_coe_le_norm⟩)
      (A.measurable_physical_polygon_pathSup F H)
      (fun j => ⟨_,fun n => ((hr j).choose_spec n).2⟩)
      _ hp hmp (fun _ _ => 0) (fun _ => measurable_const) (fun _ => memLp_const (0:ℝ))
      (by simp) (fun n ω t => by
        change ‖A.physicalPolygonPath F H n ω t - A.physicalPolygonPath F H n ω t‖ ≤ 0
        simp)

end AdaptiveRule

/-- The same continuous Gaussian law handles each rule satisfying the
moment bounds. The next theorem discharges those bounds for the oracle. -/
theorem rawPhysicalLaw_of_moments (M : Model d) (hκ : 0 < κ) (hH : 0 ≤ H)
    (F : Fin a → PhysicalTest d) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      RawPhysicalEvaluations M κ F Q ∧
      ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
        A.FloorMoments H → A.RawPhysicalPathCLT κ F Q := by
  obtain ⟨c,C,h⟩ := rawBand_exists M hκ H
  obtain ⟨Q,hL,both⟩ := commonGaussianRecordCutPathLaw M h.pos h.lt.le κ hH (fun i => (F i).basis)
  have hl := h.physicalEvaluations (physicalEvaluations_of_recordCut M κ h.pos h.lt.le hH F Q hL)
  refine ⟨_,hl,?_⟩
  intro A hA ha
  obtain ⟨S,hS,hagree⟩ := h.reference hH hA
  exact S.raw_path A κ h.pos h.lt.le hS hH F Q hl (both S hS) ha
    (measurableSet_clipActivation M c C κ H) (h.activation_tendsto hH)
    (fun n ω hω => (hagree n ω hω).physicalValue F)

theorem rawOracleGaussianPhysicalPathLaw_with_moments (M : Model d) (hκ : 0 < κ)
    (hH : 0 ≤ H) (F : Fin a → PhysicalTest d) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      RawPhysicalEvaluations M κ F Q ∧ (rawOracleRule M κ).RawPhysicalPathCLT κ F Q := by
  obtain ⟨Q,hL,h⟩ := rawPhysicalLaw_of_moments M hκ hH F
  exact ⟨Q,hL,h _ (.inr rfl) (rawOracle_floorMoments M hκ hH)⟩

theorem commonRawGaussianPhysicalPathLaw_of_moments (M : Model d) (hκ : 0 < κ)
    (hH : 0 ≤ H) (hb : (rawRule M κ).FloorMoments H) (F : Fin a → PhysicalTest d) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      RawPhysicalEvaluations M κ F Q ∧ ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
        A.RawPhysicalPathCLT κ F Q := by
  obtain ⟨Q,hL,h⟩ := rawPhysicalLaw_of_moments M hκ hH F
  refine ⟨Q,hL,fun A hA => h A hA ?_⟩
  rcases hA with rfl | rfl
  · exact hb
  · exact rawOracle_floorMoments M hκ hH

end ParticleReview
