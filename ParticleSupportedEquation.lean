module

public import ParticleSupported
import all EvidencePositiveEquation

/-! # First-time equation of a supported response for a fixed schedule

Slice each simplex at the earliest coordinate as in the C1 equation.
For the generator measure use the pushforward of all attempted moves
from the actual seed. No spatial continuity or reversibility is needed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview

variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {f : Point d → ℝ} {s t C : ℝ}

theorem supportedStep_measure (s : ℝ) (x : Point d) :
    ∃ μ : Measure (Point d), IsFiniteMeasure μ ∧ ∀ f : Point d → ℝ, Measurable f →
      ∀ C : ℝ, (∀ y, |f y| ≤ C) → supportedStep S s f x = ∫ y, f y ∂μ := by
  by_cases hx : M.mass x < r s
  · let ν := Measure.pi (fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw)
    have hm : Measurable (S.walk (r s) x) :=
      S.measurable_walk measurable_const measurable_const measurable_id
    refine ⟨ν.map (S.walk (r s) x), inferInstance, fun g hg B hb => ?_⟩
    rw [supportedStep,cutTest,ite_eq_left hx,integral_map hm.aemeasurable hg.aestronglyMeasurable]
    exact (S.integral_walk _ x g hg hb).symm
  · exact ⟨0,inferInstance,fun _ _ _ _ => by simp [supportedStep,cutTest,hx]⟩

theorem supportedStep_integral {A : Type*} [MeasurableSpace A]
    (s : ℝ) (x : Point d) (ν : Measure A) [IsFiniteMeasure ν]
    {F : A → Point d → ℝ} (hF : Measurable (Function.uncurry F)) {B : ℝ}
    (hb : ∀ y z, |F y z| ≤ B) :
    supportedStep S s (fun z => ∫ y, F y z ∂ν) x =
      ∫ y, supportedStep S s (F y) x ∂ν := by
  obtain ⟨μ,hμ,he⟩ := supportedStep_measure S s x
  have hi : Integrable (Function.uncurry F) (ν.prod μ) :=
    .of_bound hF.aestronglyMeasurable B (ae_of_all _ fun p => hb p.1 p.2)
  rw [he (fun z => ∫ y, F y z ∂ν) (hF.stronglyMeasurable.integral_prod_left'.measurable)
    (B * ν.real univ) (fun z => norm_integral_le_of_norm_le_const
      (f := fun y => F y z) (ae_of_all _ fun y => hb y z)), ← integral_integral_swap hi]
  exact integral_congr_ae (ae_of_all _ fun y =>
    (he _ (hF.comp (measurable_const.prodMk measurable_id)) B (hb y)).symm)

private theorem first_slice (s t : ℝ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ C)
    (k : ℕ) (x : Point d) :
    IntegrableOn (fun v => supportedStep S v (supportedTerm S v t f k) x) (Ioo s t) ∧
    supportedTerm S s t f (k+1) x =
      ∫ v in Ioo s t, supportedStep S v (supportedTerm S v t f k) x := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  let F := (timeSimplex (k+1) s t).indicator (fun u => supportedWord S u f x)
  have hi : Integrable F := (integrable_indicator_iff (measurableSet_timeSimplex _ _ _)).mpr
    (IntegrableOn.of_bound (timeSimplex_volume_lt_top _ _ _)
      ((measurable_supportedWord S _ hf).comp (measurable_id.prodMk
        (measurable_const (a := x)))).aestronglyMeasurable C
      (ae_of_all _ fun u => abs_supportedWord_le S u hb x))
  have hp := volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  have hprod : Integrable (fun p => F (e.symm p)) (volume.prod volume) :=
    (hp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hi
  have hslice (v : ℝ) : (∫ w, F (e.symm (v,w))) = (Ioo s t).indicator
      (fun v => supportedStep S v (supportedTerm S v t f k) x) v := by
    have he (w) : e.symm (v,w) = Fin.cons v w := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hm (w) : e.symm (v,w) ∈ timeSimplex (k+1) s t ↔
        v ∈ Ioo s t ∧ w ∈ timeSimplex k v t := by rw [he,cons_simplex]
    by_cases hv : v ∈ Ioo s t
    · have : IsFiniteMeasure (volume.restrict (timeSimplex k v t)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact timeSimplex_volume_lt_top ..⟩
      rw [indicator_of_mem hv, show supportedTerm S v t f k =
        (fun y => ∫ u in timeSimplex k v t, supportedWord S u f y) from rfl,
        supportedStep_integral S v x _
          (F := fun u => supportedWord S u f) (measurable_supportedWord S k hf)
          (fun u => abs_supportedWord_le S u hb), ← integral_indicator (measurableSet_timeSimplex k v t)]
      apply integral_congr_ae (ae_of_all _ _)
      intro w
      by_cases hw : w ∈ timeSimplex k v t
      · dsimp only [F]
        rw [indicator_of_mem ((hm w).mpr ⟨hv,hw⟩), indicator_of_mem hw, he]
        exact congrFun (supportedWord_cons S v w f) x
      · simp [F,(hm w).not.mpr (by simp [hw]),hw]
    · rw [indicator_of_notMem hv]
      simp [F, fun w => (hm w).not.mpr (by simp [hv])]
  constructor
  · apply (integrable_indicator_iff measurableSet_Ioo).mp
    exact hprod.integral_prod_left.congr (ae_of_all _ hslice)
  · rw [supportedTerm, ← integral_indicator (measurableSet_timeSimplex _ _ _)]
    change (∫ u, F u) = _
    rw [← hp.symm.integral_comp' F]
    change (∫ p, F (e.symm p) ∂volume.prod volume) = _
    rw [integral_prod _ hprod, ← integral_indicator measurableSet_Ioo]
    exact integral_congr_ae (ae_of_all _ hslice)

private theorem generator_sum (hst : s ≤ t)
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ C) (x : Point d) :
    supportedStep S s (supportedEvolution S s t f) x =
      ∑' k, supportedStep S s (supportedTerm S s t f k) x := by
  obtain ⟨μ,hμ,he⟩ := supportedStep_measure S s x
  have hm := measurable_supportedTerm S s t hf
  have hi (k : ℕ) : Integrable (supportedTerm S s t f k) μ :=
    .of_bound (hm k).aestronglyMeasurable _ (ae_of_all _ (abs_supportedTerm_le S hst hb k))
  rw [he (supportedEvolution S s t f) (Measurable.tsum hm) _ (abs_supportedEvolution_le S hst hb)]
  unfold supportedEvolution
  rw [sum_under_integral hi ((Real.summable_pow_div_factorial (t-s)).mul_left C)
    (fun k => ae_of_all _ (abs_supportedTerm_le S hst hb k))]
  exact tsum_congr fun k => (he _ (hm k) _ (abs_supportedTerm_le S hst hb k)).symm

theorem supportedEvolution_eq_first (hst : s ≤ t)
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ C) (x : Point d) :
    supportedEvolution S s t f x =
      f x + ∫ u in Ioo s t, supportedStep S u (supportedEvolution S u t f) x := by
  have hb' : Summable (fun k => C * ((t-s)^k / k.factorial)) :=
    (Real.summable_pow_div_factorial (t-s)).mul_left C
  have hsum : Summable (fun k => supportedTerm S s t f k x) :=
    .of_norm_bounded hb' (fun k => abs_supportedTerm_le S hst hb k x)
  have hi := first_slice S s t hf hb
  have : IsFiniteMeasure (volume.restrict (Ioo s t)) := ⟨by simp [Real.volume_Ioo]⟩
  rw [supportedEvolution, hsum.tsum_eq_zero_add, supportedTerm_zero]
  congr 1
  let F := fun k u => supportedStep S u (supportedTerm S u t f k) x
  have hF (k) : IntegrableOn (F k) (Ioo s t) := (hi k x).1
  have hbound (k) : ∀ᵐ u ∂volume.restrict (Ioo s t), |F k u| ≤ C * ((t-s)^k / k.factorial) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hC := (abs_nonneg _).trans (hb x)
    refine (abs_supportedStep_le S u (abs_supportedTerm_le S hu.2.le hb k) x).trans ?_
    gcongr
    · exact sub_nonneg.mpr hu.2.le
    · exact hu.1.le
  refine (tsum_congr (fun k => (hi k x).2)).trans ?_
  rw [← sum_under_integral hF hb' hbound]
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu =>
    (generator_sum S hu.2.le hf hb x).symm

/-- Absolute integrability of the forcing in the first-time equation. -/
theorem integrableOn_backward_supported (hs : 0 ≤ s)
    (hz : ∀ x, r t ≤ M.mass x → f x = 0) (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ C) (x : Point d) :
    IntegrableOn (fun u => supportedStep S u (refreshBackward M S.moves u t f) x) (Ioo s t) := by
  let F (u : ℝ) := refreshBackward M S.moves (max 0 u) t f
  have hF : Measurable (Function.uncurry F) :=
    measurable_refreshBackward_param M S.moves S.markov_moves
      (measurable_const.max measurable_fst) measurable_const (fun _ => le_max_left ..)
      measurable_snd (f := fun _ => f) (hf.comp measurable_snd)
  have hr : Measurable r := Real.measurable_exp.comp measurable_id.neg
  have hG : Measurable (fun u => supportedStep S u (F u) x) :=
    Measurable.ite (measurableSet_lt measurable_const hr)
      (measurable_refreshProduct_eval M S.moves S.markov_moves hr measurable_const hF)
      measurable_const
  have he : EqOn (fun u => supportedStep S u (F u) x)
      (fun u => supportedStep S u (refreshBackward M S.moves u t f) x) (Ioo s t) :=
    fun u hu => by simp only [F, max_eq_right (hs.trans hu.1.le)]
  apply IntegrableOn.congr_fun _ he measurableSet_Ioo
  refine IntegrableOn.of_bound measure_Ioo_lt_top hG.aestronglyMeasurable (C*Real.exp (t-s)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  simp only [F, max_eq_right (hs.trans hu.1.le)]
  refine (abs_supportedStep_le S u
    (abs_backward_supported_le S (hs.trans hu.1.le) hu.2.le hz hb) x).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_sub_left hu.1.le _))
    ((abs_nonneg _).trans (hb x))

/-- First-time equation on the original ordered response for any terminal
test vanishing on and outside its terminal shell. -/
theorem backward_supported_eq_first (hs : 0 ≤ s) (hst : s ≤ t)
    (hz : ∀ x, r t ≤ M.mass x → f x = 0) (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ C) (x : Point d) :
    refreshBackward M S.moves s t f x = f x +
      ∫ u in Ioo s t, supportedStep S u (refreshBackward M S.moves u t f) x := by
  rw [backward_supported S hs hst hz, supportedEvolution_eq_first S hst hf hb]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only
  rw [backward_supported S (hs.trans hu.1.le) hu.2.le hz]

end ParticleReview
