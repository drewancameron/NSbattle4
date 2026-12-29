module

public import ParticleHorizonPathLaw

/-! # Restriction of the Gaussian comparison law

A shorter observation interval can have its own cap. The comparison
law depends only on the covariance on that interval. Restriction is a
contraction for the uniform norm and for Lévy–Prokhorov distance.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling Metric
namespace ParticleReview.Shrinking
variable {d a : ℕ} {M : Model d} {B D : ℝ}
  {W V : ∀ n, Noise M.toSamplerData n → ℝ → Fin a → ℝ}
  {K : ℝ → Fin a → ℝ → Fin a → ℝ}
  {P : ProbabilityMeasure (LimitPaths D (Fin a))}
  {Q : ProbabilityMeasure (LimitPaths B (Fin a))}

def prefixTime (h : B ≤ D) (t : ClockInterval B) : ClockInterval D :=
  ⟨t,t.2.1,t.2.2.trans h⟩

def prefixPath (h : B ≤ D) (w : LimitPaths D (Fin a)) : LimitPaths B (Fin a) :=
  ⟨fun t => w (prefixTime h t),
    w.continuous.comp (continuous_subtype_val.subtype_mk _)⟩

theorem prefixPath_dist (h : B ≤ D) (w v : LimitPaths D (Fin a)) :
    dist (prefixPath h w) (prefixPath h v) ≤ dist w v :=
  (ContinuousMap.dist_le dist_nonneg).mpr fun t =>
    ContinuousMap.dist_apply_le_dist (f := w) (g := v) (prefixTime h t)

theorem measurable_prefixPath (h : B ≤ D) :
    Measurable (prefixPath (a := a) h) :=
  (LipschitzWith.mk_one (prefixPath_dist h)).continuous.measurable

/-- Consistency under restriction. Only the evaluation kernel is shared.
The finite rows W and V may use different search caps. -/
theorem pathLaw_prefix (hb : 0 ≤ B) (h : B ≤ D)
    (hp : ScheduledPathCLT M D W K P) (hq : ScheduledPathCLT M B V K Q) :
    P.map (prefixPath h) = Q := by
  apply fixedPathLaw_ext hb
  intro p t i
  apply Subtype.ext
  change (P.toMeasure.map (prefixPath h)).map (pathEvaluation t i) =
    Q.toMeasure.map (pathEvaluation t i)
  rw [Measure.map_map (continuous_pathEvaluation t i).measurable (measurable_prefixPath h)]
  exact (hp.evaluations p (prefixTime h ∘ t) i).2.trans (hq.evaluations p t i).2.symm

theorem prefixPath_levy (h : B ≤ D) (μ ν : Measure (LimitPaths D (Fin a)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    levyProkhorovDist (μ.map (prefixPath h)) (ν.map (prefixPath h)) ≤
      levyProkhorovDist μ ν := by
  apply ENNReal.toReal_mono (levyProkhorovEDist_ne_top μ ν)
  apply levyProkhorovEDist_le_of_forall
  intro ε A he _ ha
  have hm := measurable_prefixPath (a := a) h
  have hs : thickening ε.toReal (prefixPath h ⁻¹' A) ⊆ prefixPath (a := a) h ⁻¹'
      thickening ε.toReal A := by
    intro w hw
    obtain ⟨v,hv,hd⟩ := mem_thickening_iff.mp hw
    exact mem_thickening_iff.mpr ⟨prefixPath h v,hv,(prefixPath_dist h w v).trans_lt hd⟩
  rw [Measure.map_apply hm ha,Measure.map_apply hm isOpen_thickening.measurableSet,
    Measure.map_apply hm ha,Measure.map_apply hm isOpen_thickening.measurableSet]
  exact ⟨(left_measure_le_of_levyProkhorovEDist_lt he (hm ha)).trans
    (add_le_add_left (measure_mono hs) _),
    (right_measure_le_of_levyProkhorovEDist_lt he (hm ha)).trans
    (add_le_add_left (measure_mono hs) _)⟩

end ParticleReview.Shrinking
