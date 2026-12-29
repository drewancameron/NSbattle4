module

public import ParticleLateHorizonVisit
public import ParticleHorizonRaw
import all InitialPathCLT

/-! # A limit on expanding Gaussian path comparison

The nonnegative half-line has probability at least one half under
every centered Gaussian, including one of variance zero. Test the
second raw comparison inequality at the right endpoint. This works
for arbitrary row-dependent laws and search caps, and allows a
nonvanishing allowance up to one quarter.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
open scoped NNReal
namespace ParticleReview.Shrinking
variable {d a : ℕ} {H : ℕ → ℝ}

private theorem gaussian_nonnegative (v : ℝ≥0) : 1/2 ≤ (gaussianReal 0 v).real (Ici 0) := by
  have hneg : (gaussianReal 0 v).map (fun x => -x) = gaussianReal 0 v := by
    rw [gaussianReal_map_neg,neg_zero]
  have hp : (fun x : ℝ => -x) ⁻¹' Iic 0 = Ici 0 := by ext; simp
  have he := congrArg (fun m : Measure ℝ => m.real (Iic 0)) hneg
  change ((gaussianReal 0 v).map (fun x => -x)).real (Iic 0) = _ at he
  rw [measureReal_def, Measure.map_apply measurable_neg measurableSet_Iic,hp] at he
  change (gaussianReal 0 v).real (Ici 0) = (gaussianReal 0 v).real (Iic 0) at he
  have ht := measureReal_union_le (μ := gaussianReal 0 v) (Iic 0) (Ici 0)
  rw [Iic_union_Ici,probReal_univ] at ht
  linarith

theorem RawComparison.nonnegative {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B ε : ℝ} {W : Ω → ClockInterval B → Fin a → ℝ}
    {Q : ProbabilityMeasure (LimitPaths B (Fin a))} (h : RawComparison μ W Q ε)
    (he : ε ≤ 1/4) (t : ClockInterval B) (i : Fin a) {v : ℝ≥0}
    (hg : Q.toMeasure.map (fun w => w t i) = gaussianReal 0 v) :
    1/4 ≤ μ.real {ω | -1 ≤ W ω t i} := by
  let A := {w : ClockInterval B → Fin a → ℝ | 0 ≤ w t i}
  obtain ⟨U,_,hU,hu⟩ := (h A).2
  have h1 : U ⊆ {ω | -1 ≤ W ω t i} := by
    intro ω hω
    obtain ⟨w,hw,s,hs,hd⟩ := hU hω
    have hx := (dist_pi_le_iff (dist_nonneg.trans (hd t))).mp (hd t) i
    rw [Real.dist_eq,abs_le] at hx
    change 0 ≤ w t i at hw
    change -1 ≤ W ω t i
    linarith only [hw,hs,hx.1,he]
  have hc : Continuous (fun w : LimitPaths B (Fin a) => w t i) :=
    (continuous_apply i).comp (continuous_eval_const t)
  have hm := hc.measurable
  have h2 := gaussian_nonnegative v
  rw [← hg,measureReal_def,Measure.map_apply hm measurableSet_Ici] at h2
  have h3 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩) hu
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top] at h3
  have h4 : (ENNReal.ofReal ε).toReal ≤ 1/4 := by
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal he)
  refine le_trans ?_ (measureReal_mono h1)
  change 1/2 ≤ (Q.toMeasure {w | (⇑w) ∈ A}).toReal at h2
  rw [measureReal_def]
  linarith only [h2,h3,h4]

private theorem eval_gaussian {M : Model d} {B : ℝ}
    {W : ∀ n, Noise M.toSamplerData n → ℝ → Fin a → ℝ}
    {K : ℝ → Fin a → ℝ → Fin a → ℝ} {Q : ProbabilityMeasure (LimitPaths B (Fin a))}
    (h : ScheduledPathCLT M B W K Q) (t : ClockInterval B) (i : Fin a) :
    ∃ v : ℝ≥0, Q.toMeasure.map (fun w => w t i) = gaussianReal 0 v := by
  let T := fun _ : Fin 1 => t
  let I := fun _ : Fin 1 => i
  let V := pathCovariance K T I
  obtain ⟨hp,hg⟩ := h.evaluations 1 T I
  have he : 0 ≤ V 0 0 ∧ (multivariateGaussian 0 V).map (fun z => z 0) =
      gaussianReal 0 (V 0 0).toNNReal := by
    simpa only [Fin.sum_univ_one,one_mul] using
      gaussian_initial_linear_form hp (fun _ : Fin 1 => 0) (fun _ => 1)
  let L := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  change Q.toMeasure.map (pathEvaluation T I) = multivariateGaussian 0 V at hg
  refine ⟨_,Eq.trans ?_ he.2⟩
  change _ = (multivariateGaussian 0 V).map L
  rw [← hg,Measure.map_map L.continuous.measurable (continuous_pathEvaluation T I).measurable]
  rfl

/-- The physical clock error cannot admit a centered Gaussian raw
comparison, even with variance chosen anew for each horizon. -/
theorem gaussian_horizon_raw_failure (M : Model d)
    (hH : Tendsto (fun n => H n - Real.log (population n)) atTop atTop) :
    ∀ᶠ n in atTop, ∀ (hn : 0 ≤ H n) (Q : ProbabilityMeasure (LimitPaths (H n) (Fin 1)))
      {ε : ℝ} {v : ℝ≥0}, ε ≤ 1/4 →
      Q.toMeasure.map (fun w => w ⟨H n,hn,le_rfl⟩ 0) = gaussianReal 0 v →
      ¬ RawComparison (runLaw M.toSamplerData n)
        (fun ω t _ => physicalClockError (.gaussian M) n ω t) Q ε := by
  filter_upwards [(gaussian_horizon_clock_lag M hH 1).eventually_lt_const
    (by norm_num : (0:ℝ) < 1/4)] with n hn
  intro ht Q ε v hε hg hr
  apply hn.not_ge
  apply (hr.nonnegative hε _ 0 hg).trans
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  let R := Real.sqrt (population n)
  let T := physicalClock (.gaussian M) n ω (H n)
  have hR : 1 ≤ R := Real.one_le_sqrt.mpr
    (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
  change -1 ≤ R * (T-H n) at hω
  change H n - T ≤ 1
  apply le_of_mul_le_mul_left _ (one_pos.trans_le hR)
  linarith only [hR,hω]

/-- The moving unit cut is a coordinate of the joint scheduled law.
Every search cap and every centered Gaussian law at the terminal
coordinate fail together once the window exceeds log N by a diverging
amount. -/
theorem gaussian_horizon_unit_failure (M : Model d)
    (hH : Tendsto (fun n => H n - Real.log (population n)) atTop atTop)
    {F : Fin a → PathTest d} {i : Fin a} (hi : F i = .record (.unitCut d)) :
    ∀ᶠ n in atTop, ∀ (hn : 0 ≤ H n) (Q : ProbabilityMeasure (LimitPaths (H n) (Fin a)))
      (cap : ℝ) {ε : ℝ} {v : ℝ≥0}, ε ≤ 1/4 →
      Q.toMeasure.map (fun w => w ⟨H n,hn,le_rfl⟩ i) = gaussianReal 0 v →
      ¬ RawComparison (runLaw M.toSamplerData n)
        (fun ω t => jointPathValue (.gaussian M) F cap n ω t) Q ε := by
  have hl := gaussian_horizon_visit M hH 0 (ε := 1/2) ⟨by norm_num,by norm_num⟩
  filter_upwards [hl.eventually_lt_const (by norm_num : (0:ℝ) < 1/4),
    eventually_ge_atTop 2] with n hn hn'
  intro ht Q cap ε v hε hg hr
  apply hn.not_ge
  apply (hr.nonnegative hε _ i hg).trans
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  let R := Real.sqrt (population n)
  have hR : 2 ≤ R := by
    apply (Real.le_sqrt (by norm_num) (by unfold population; positivity)).mpr
    unfold population
    have : (2:ℝ) ≤ n := by exact_mod_cast hn'
    linarith
  change -1 ≤ jointPathValue (.gaussian M) F cap n ω (H n) i at hω
  simp only [jointPathValue,hi,PathTest.observation,PathTest.centre,RecordCutTest.test,
    RecordCutTest.unitCut,ite_true,fluidRecordMean_cutTest,fluidLiveMean_one M ht] at hω
  let X := (RefreshSchedule.gaussian M).recordAt n ω (H n) (rankMark M (r (H n)))
  change -1 ≤ R * (X - 1) at hω
  simp only [sub_zero]
  change 1/2 ≤ X
  apply le_of_mul_le_mul_left _ (by linarith : 0 < R)
  linarith only [hω,hR]

/-- In particular the consistent family of fixed-window laws in
`growingRawCLT` cannot supply these expanding windows. -/
theorem gaussian_growingRaw_obstruction (M : Model d)
    (hH : Tendsto (fun n => H n - Real.log (population n)) atTop atTop)
    {F : Fin a → PathTest d} {i : Fin a} (hi : F i = .record (.unitCut d)) :
    ∀ᶠ n in atTop, ∀ (Q : ProbabilityMeasure (LimitPaths (H n) (Fin a)))
      (cap : ℝ) {ε : ℝ}, ε ≤ 1/4 →
      ScheduledPathCLT M (H n) (jointPathValue (.gaussian M) F (H n+1))
        (jointPathCov (.gaussian M) F) Q →
      ¬ RawComparison (runLaw M.toSamplerData n)
        (fun ω t => jointPathValue (.gaussian M) F cap n ω t) Q ε := by
  filter_upwards [gaussian_horizon_unit_failure M hH hi,
    (horizon_atTop hH).eventually (eventually_ge_atTop 0)] with n hn ht
  intro Q cap ε hε hQ
  obtain ⟨v,hv⟩ := eval_gaussian hQ ⟨H n,ht,le_rfl⟩ i
  exact hn ht Q cap hε hv

end ParticleReview.Shrinking
