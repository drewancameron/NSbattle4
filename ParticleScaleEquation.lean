module

public import ParticleScaleResponse
import all EvidencePositiveEquation

/-! # Earliest-time equation for a deterministic time-dependent schedule

At a fixed earliest time the replacement uses that time's schedule.
The remaining simplex carries the full time-dependent evolution. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview

variable {d : ℕ} {M : Model d} (S : ℝ → RefreshSchedule M) (hm : ScaleMeasurable S)
  {f : Point d → ℝ} {s t C : ℝ}

include hm

private theorem first_slice (s t : ℝ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ C)
    (k : ℕ) (x : Point d) :
    IntegrableOn (fun v => supportedStep (S v) v (scaleTerm S v t f k) x) (Ioo s t) ∧
    scaleTerm S s t f (k+1) x =
      ∫ v in Ioo s t, supportedStep (S v) v (scaleTerm S v t f k) x := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  let F := (timeSimplex (k+1) s t).indicator (fun u => scaleWord S u f x)
  have hi : Integrable F := (integrable_indicator_iff (measurableSet_timeSimplex _ _ _)).mpr
    (IntegrableOn.of_bound (timeSimplex_volume_lt_top _ _ _)
      ((measurable_scaleWord S hm _ hf hb).comp (measurable_id.prodMk
        (measurable_const (a := x)))).aestronglyMeasurable C
      (ae_of_all _ fun u => abs_scaleWord_le S u hb x))
  have hp := volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  have hprod : Integrable (fun p => F (e.symm p)) (volume.prod volume) :=
    (hp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hi
  have hslice (v : ℝ) : (∫ w, F (e.symm (v,w))) = (Ioo s t).indicator
      (fun v => supportedStep (S v) v (scaleTerm S v t f k) x) v := by
    have he (w) : e.symm (v,w) = Fin.cons v w := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hmem (w) : e.symm (v,w) ∈ timeSimplex (k+1) s t ↔
        v ∈ Ioo s t ∧ w ∈ timeSimplex k v t := by rw [he,cons_simplex]
    by_cases hv : v ∈ Ioo s t
    · have : IsFiniteMeasure (volume.restrict (timeSimplex k v t)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact timeSimplex_volume_lt_top ..⟩
      rw [indicator_of_mem hv, show scaleTerm S v t f k =
        (fun y => ∫ u in timeSimplex k v t, scaleWord S u f y) from rfl,
        supportedStep_integral (S v) v x _
          (F := fun u => scaleWord S u f) (measurable_scaleWord S hm k hf hb)
          (fun u => abs_scaleWord_le S u hb), ← integral_indicator (measurableSet_timeSimplex k v t)]
      apply integral_congr_ae (ae_of_all _ _)
      intro w
      by_cases hw : w ∈ timeSimplex k v t
      · dsimp only [F]
        rw [indicator_of_mem ((hmem w).mpr ⟨hv,hw⟩), indicator_of_mem hw, he]
        exact congrFun (scaleWord_cons S v w f) x
      · simp [F,(hmem w).not.mpr (by simp [hw]),hw]
    · rw [indicator_of_notMem hv]
      simp [F, fun w => (hmem w).not.mpr (by simp [hv])]
  constructor
  · apply (integrable_indicator_iff measurableSet_Ioo).mp
    exact hprod.integral_prod_left.congr (ae_of_all _ hslice)
  · rw [scaleTerm, ← integral_indicator (measurableSet_timeSimplex _ _ _)]
    change (∫ u, F u) = _
    rw [← hp.symm.integral_comp' F]
    change (∫ p, F (e.symm p) ∂volume.prod volume) = _
    rw [integral_prod _ hprod, ← integral_indicator measurableSet_Ioo]
    exact integral_congr_ae (ae_of_all _ hslice)

private theorem generator_sum (hst : s ≤ t)
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ C) (x : Point d) :
    supportedStep (S s) s (scaleEvolution S s t f) x =
      ∑' k, supportedStep (S s) s (scaleTerm S s t f k) x := by
  obtain ⟨μ,hμ,he⟩ := supportedStep_measure (S s) s x
  have hm := measurable_scaleTerm S hm s t hf hb
  have hi (k : ℕ) : Integrable (scaleTerm S s t f k) μ :=
    .of_bound (hm k).aestronglyMeasurable _ (ae_of_all _ (abs_scaleTerm_le S hst hb k))
  rw [he (scaleEvolution S s t f) (Measurable.tsum hm) _ (abs_scaleEvolution_le S hst hb)]
  unfold scaleEvolution
  rw [sum_under_integral hi ((Real.summable_pow_div_factorial (t-s)).mul_left C)
    (fun k => ae_of_all _ (abs_scaleTerm_le S hst hb k))]
  exact tsum_congr fun k => (he _ (hm k) _ (abs_scaleTerm_le S hst hb k)).symm

theorem scaleEvolution_eq_first (hst : s ≤ t)
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ C) (x : Point d) :
    scaleEvolution S s t f x =
      f x + ∫ u in Ioo s t, supportedStep (S u) u (scaleEvolution S u t f) x := by
  have hb' : Summable (fun k => C * ((t-s)^k / k.factorial)) :=
    (Real.summable_pow_div_factorial (t-s)).mul_left C
  have hsum : Summable (fun k => scaleTerm S s t f k x) :=
    .of_norm_bounded hb' (fun k => abs_scaleTerm_le S hst hb k x)
  have hi := first_slice S hm s t hf hb
  have : IsFiniteMeasure (volume.restrict (Ioo s t)) := ⟨by simp [Real.volume_Ioo]⟩
  rw [scaleEvolution, hsum.tsum_eq_zero_add, scaleTerm_zero]
  congr 1
  let F := fun k u => supportedStep (S u) u (scaleTerm S u t f k) x
  have hF (k) : IntegrableOn (F k) (Ioo s t) := (hi k x).1
  have hbound (k) : ∀ᵐ u ∂volume.restrict (Ioo s t), |F k u| ≤ C * ((t-s)^k / k.factorial) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hC := (abs_nonneg _).trans (hb x)
    refine (abs_supportedStep_le (S u) u (abs_scaleTerm_le S hu.2.le hb k) x).trans ?_
    gcongr
    · exact sub_nonneg.mpr hu.2.le
    · exact hu.1.le
  refine (tsum_congr (fun k => (hi k x).2)).trans ?_
  rw [← sum_under_integral hF hb' hbound]
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu =>
    (generator_sum S hm hu.2.le hf hb x).symm

/-- The terminal strict unit cut is the inhomogeneous term. -/
theorem scaleResponse_eq_first (_hs : 0 ≤ s) (hst : s ≤ t) (x : Point d) :
    scaleResponse S s t x = cutTest M (r t) (fun _ => 1) x +
      ∫ u in Ioo s t, supportedStep (S u) u (scaleResponse S u t) x :=
  scaleEvolution_eq_first S hm hst (scaleCut_measurable M t) (scaleCut_bound M t) x

theorem integrableOn_scaleStep (s b : ℝ) (x : Point d) :
    IntegrableOn (fun u => supportedStep (S u) u (scaleResponse S u b) x) (Ioo s b) := by
  have hf := (measurable_scaleStep S hm b).comp
    (measurable_id.prodMk (measurable_const (a := x)))
  refine IntegrableOn.of_bound measure_Ioo_lt_top hf.aestronglyMeasurable (Real.exp (b-s)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact (abs_supportedStep_le (S u) u (abs_scaleResponse_le S hu.2.le) x).trans
    (Real.exp_le_exp.mpr (sub_le_sub_left hu.1.le b))

end ParticleReview
