module

public import EvidenceFittedResponse
import AngularTrace

/-! # First-time equation for the C1 positive evolution

Slice each ordered simplex at its earliest coordinate. The generator acts
on the suffix, which is integrated against the physical finite-step kernel.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d k : ℕ} {s t : ℝ}

theorem measurable_positiveGenerator_family {A : Type*} [MeasurableSpace A] (M : Model d)
    {u : A → ℝ} (hu : Measurable u) {F : A → Point d → ℝ}
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : A × Point d => positiveGenerator M (u p.1) (F p.1) p.2) := by
  have hr : Measurable (fun y => r (u y)) := Real.measurable_exp.comp hu.neg
  exact Measurable.ite
    (measurableSet_lt (M.measurable_mass.comp measurable_snd) (hr.comp measurable_fst))
    (measurable_curve_replacement M hr hF) measurable_const

theorem abs_positiveGenerator_le (M : Model d) (u : ℝ) {f : Point d → ℝ}
    {C : ℝ} (hb : ∀ y, |f y| ≤ C) (x : Point d) : |positiveGenerator M u f x| ≤ C := by
  unfold positiveGenerator cutTest
  split
  · exact abs_iterate_attemptTest_le M _ M.T hb x
  · simpa using (abs_nonneg _).trans (hb x)

/-- At positive time the seed either fails the cut or a full T-step walk is
performed. Only a finite measure is needed for the interchange below. -/
theorem positiveGenerator_measure (M : Model d) {u : ℝ} (hu : 0 < u) (x : Point d) :
    ∃ μ : Measure (Point d), IsFiniteMeasure μ ∧ ∀ f : Point d → ℝ, Measurable f →
      ∀ C : ℝ, (∀ y, |f y| ≤ C) → positiveGenerator M u f x = ∫ y, f y ∂μ := by
  by_cases hx : M.mass x < r u
  · let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr M.dim
    obtain ⟨m,hm⟩ := M.minimum_zero
    obtain ⟨w,hw⟩ := exists_norm_eq (Point d) (zero_le_one : (0:ℝ) ≤ 1)
    obtain ⟨z,hz⟩ : ∃ z, M.mass z = r u :=
      ⟨_,M.mass_shellPoint_inverse hm ⟨r u, Real.exp_pos _,
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩ ⟨w,mem_sphere_zero_iff_norm.mpr hw⟩⟩
    let K := metropolisKernel M.toSamplerData (M.likelihood z)
    let _ := kernelPower_markov K M.T
    refine ⟨(K ^ M.T) x, inferInstance, fun f hf C hb => ?_⟩
    rw [positiveGenerator,cutTest,ite_eq_left hx,replacementTest,← hz]
    exact (integral_metropolisKernel_pow_eq_iterate_attemptTest M
      M.likelihood_lt_iff_mass_lt z M.T f hf hb x).symm
  · exact ⟨0,inferInstance, fun f _ _ _ => by simp [positiveGenerator,cutTest,hx]⟩

theorem positiveGenerator_integral {A : Type*} [MeasurableSpace A] (M : Model d)
    {u : ℝ} (hu : 0 < u) (x : Point d) (ν : Measure A) [IsFiniteMeasure ν]
    {F : A → Point d → ℝ} (hF : Measurable (Function.uncurry F)) {B : ℝ}
    (hb : ∀ y z, |F y z| ≤ B) :
    positiveGenerator M u (fun z => ∫ y, F y z ∂ν) x =
      ∫ y, positiveGenerator M u (F y) x ∂ν := by
  obtain ⟨μ,hμ,he⟩ := positiveGenerator_measure M hu x
  have hi : Integrable (Function.uncurry F) (ν.prod μ) :=
    .of_bound hF.aestronglyMeasurable B (ae_of_all _ fun p => hb p.1 p.2)
  rw [he (fun z => ∫ y, F y z ∂ν) (hF.stronglyMeasurable.integral_prod_left'.measurable)
    (B * ν.real univ) (fun z => norm_integral_le_of_norm_le_const
      (f := fun y => F y z) (ae_of_all _ fun y => hb y z)), ← integral_integral_swap hi]
  exact integral_congr_ae (ae_of_all _ fun y =>
    (he _ (hF.comp (measurable_const.prodMk measurable_id)) B (hb y)).symm)

private theorem cons_simplex (v : ℝ) (u : Fin k → ℝ) :
    Fin.cons v u ∈ timeSimplex (k+1) s t ↔ v ∈ Ioo s t ∧ u ∈ timeSimplex k v t := by
  constructor
  · rintro ⟨hm,hb⟩
    exact ⟨hb 0, fun i j h => hm (Fin.succ_lt_succ_iff.mpr h),
      fun i => ⟨hm (Fin.succ_pos i), (hb i.succ).2⟩⟩
  · rintro ⟨hv,hm,hb⟩
    constructor
    · intro i j h
      cases j using Fin.cases with
      | zero => exact False.elim (Fin.not_lt_zero _ h)
      | succ j =>
        cases i using Fin.cases with
        | zero => exact (hb j).1
        | succ i => exact hm (Fin.succ_lt_succ_iff.mp h)
    · intro i
      cases i using Fin.cases with
      | zero => exact hv
      | succ i => exact ⟨hv.1.trans (hb i).1, (hb i).2⟩

private theorem measurable_positiveWord (M : Model d) (k : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fun p : (Fin k → ℝ) × Point d => positiveOrderedResponse M p.1 f p.2) :=
  measurable_curveWord_param M (v := fun u : Fin k → ℝ => r ∘ u)
    (fun i => Real.measurable_exp.comp (measurable_pi_apply i).neg) (List.finRange k)
    (f := fun _ => f) (hf.comp measurable_snd)

private theorem abs_positiveWord (M : Model d) (u : Fin k → ℝ) {f : Point d → ℝ}
    {B : ℝ} (hb : ∀ z, |f z| ≤ B) (x : Point d) : |positiveOrderedResponse M u f x| ≤ B :=
  abs_curveWord_le M (r ∘ u) (List.finRange k) hb x

private theorem positiveTerm_integral (M : Model d) (k : ℕ) (s t : ℝ)
    (f : Point d → ℝ) (x : Point d) :
    positiveEvolutionTerm M s t f k x = ∫ u in timeSimplex k s t, positiveOrderedResponse M u f x := by
  cases k with
  | succ k => rfl
  | zero =>
    have he : timeSimplex 0 s t = univ := by ext; simp [timeSimplex,StrictMono]
    simp [positiveEvolutionTerm,he,positiveOrderedResponse,measureReal_def,volume_pi]

private theorem first_slice (M : Model d) (hs : 0 ≤ s) (t : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B) (k : ℕ) (x : Point d) :
    IntegrableOn (fun v => positiveGenerator M v (positiveEvolutionTerm M v t f k) x) (Ioo s t) ∧
    positiveEvolutionTerm M s t f (k+1) x =
      ∫ v in Ioo s t, positiveGenerator M v (positiveEvolutionTerm M v t f k) x := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  let F := (timeSimplex (k+1) s t).indicator (fun u => positiveOrderedResponse M u f x)
  have hi : Integrable F := (integrable_indicator_iff (measurableSet_timeSimplex _ _ _)).mpr
    (IntegrableOn.of_bound (timeSimplex_volume_lt_top _ _ _)
      ((measurable_positiveWord M _ hf).comp (measurable_id.prodMk
        (measurable_const (a := x)))).aestronglyMeasurable B
      (ae_of_all _ fun u => abs_positiveWord M u hb x))
  have hp := volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  have hprod : Integrable (fun p => F (e.symm p)) (volume.prod volume) :=
    (hp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hi
  have hslice (v : ℝ) : (∫ w, F (e.symm (v,w))) = (Ioo s t).indicator
      (fun v => positiveGenerator M v (positiveEvolutionTerm M v t f k) x) v := by
    have he (w) : e.symm (v,w) = Fin.cons v w := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hm (w) : e.symm (v,w) ∈ timeSimplex (k+1) s t ↔
        v ∈ Ioo s t ∧ w ∈ timeSimplex k v t := by rw [he,cons_simplex]
    by_cases hv : v ∈ Ioo s t
    · have : IsFiniteMeasure (volume.restrict (timeSimplex k v t)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact timeSimplex_volume_lt_top ..⟩
      rw [indicator_of_mem hv, show positiveEvolutionTerm M v t f k =
        (fun y => ∫ u in timeSimplex k v t, positiveOrderedResponse M u f y) from
          funext (positiveTerm_integral M k v t f),
        positiveGenerator_integral M (hs.trans_lt hv.1) x _
          (F := fun u => positiveOrderedResponse M u f) (measurable_positiveWord M k hf)
          (fun u => abs_positiveWord M u hb), ← integral_indicator (measurableSet_timeSimplex k v t)]
      apply integral_congr_ae (ae_of_all _ _)
      intro w
      by_cases hw : w ∈ timeSimplex k v t
      · dsimp only [F]
        rw [indicator_of_mem ((hm w).mpr ⟨hv,hw⟩), indicator_of_mem hw, he]
        simp [positiveOrderedResponse,List.finRange_succ,List.foldr_map]
      · simp [F,(hm w).not.mpr (by simp [hw]),hw]
    · rw [indicator_of_notMem hv]
      simp [F, fun w => (hm w).not.mpr (by simp [hv])]
  constructor
  · apply (integrable_indicator_iff measurableSet_Ioo).mp
    exact hprod.integral_prod_left.congr (ae_of_all _ hslice)
  · rw [positiveTerm_integral, ← integral_indicator (measurableSet_timeSimplex _ _ _)]
    change (∫ u, F u) = _
    rw [← hp.symm.integral_comp' F]
    change (∫ p, F (e.symm p) ∂volume.prod volume) = _
    rw [integral_prod _ hprod, ← integral_indicator measurableSet_Ioo]
    exact integral_congr_ae (ae_of_all _ hslice)

private theorem measurable_positiveTerm (M : Model d) (s t : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) (k : ℕ) : Measurable (positiveEvolutionTerm M s t f k) := by
  rw [show positiveEvolutionTerm M s t f k =
    (fun y => ∫ u in timeSimplex k s t, positiveOrderedResponse M u f y) from
      funext (positiveTerm_integral M k s t f)]
  exact (measurable_positiveWord M k hf).stronglyMeasurable.integral_prod_left'.measurable

private theorem sum_under_integral {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsFiniteMeasure μ] {F : ℕ → A → ℝ} (hi : ∀ k, Integrable (F k) μ)
    {b : ℕ → ℝ} (hb : Summable b) (h : ∀ k, ∀ᵐ x ∂μ, |F k x| ≤ b k) :
    (∫ x, ∑' k, F k x ∂μ) = ∑' k, ∫ x, F k x ∂μ := by
  symm
  apply integral_tsum_of_summable_integral_norm hi
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (f := fun k => μ.real univ * b k) ?_ (hb.mul_left _)
  intro k
  exact (integral_mono_ae (hi k).norm (integrable_const _) (h k)).trans_eq (by
    simp [smul_eq_mul])

private theorem generator_sum (M : Model d) (hs : 0 < s) (hst : s ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B) (x : Point d) :
    positiveGenerator M s (positiveEvolution M s t f) x =
      ∑' k, positiveGenerator M s (positiveEvolutionTerm M s t f k) x := by
  obtain ⟨μ,hμ,he⟩ := positiveGenerator_measure M hs x
  have hm := measurable_positiveTerm M s t hf
  have hi (k : ℕ) : Integrable (positiveEvolutionTerm M s t f k) μ :=
    .of_bound (hm k).aestronglyMeasurable _ (ae_of_all _ (abs_positiveEvolutionTerm_le M hst hb k))
  rw [he (positiveEvolution M s t f) (Measurable.tsum hm) _ (abs_positiveEvolution_le_exp M hst hb)]
  unfold positiveEvolution
  rw [sum_under_integral hi ((Real.summable_pow_div_factorial (t-s)).mul_left B)
    (fun k => ae_of_all _ (abs_positiveEvolutionTerm_le M hst hb k))]
  exact tsum_congr fun k => (he _ (hm k) _ (abs_positiveEvolutionTerm_le M hst hb k)).symm

/-- C1 (7), with the first positive generator outside the remaining ordered
evolution. This identity holds for every physical seed and bounded Borel test. -/
theorem positiveEvolution_eq_add_integral_first (M : Model d) (hs : 0 ≤ s) (hst : s ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B) (x : Point d) :
    positiveEvolution M s t f x =
      f x + ∫ u in Ioo s t, positiveGenerator M u (positiveEvolution M u t f) x := by
  have hb' : Summable (fun k => B * ((t-s)^k / k.factorial)) :=
    (Real.summable_pow_div_factorial (t-s)).mul_left B
  have hsum : Summable (fun k => positiveEvolutionTerm M s t f k x) :=
    .of_norm_bounded hb' (fun k => abs_positiveEvolutionTerm_le M hst hb k x)
  have hi := first_slice M hs t hf hb
  have : IsFiniteMeasure (volume.restrict (Ioo s t)) := ⟨by simp [Real.volume_Ioo]⟩
  rw [positiveEvolution, hsum.tsum_eq_zero_add]
  change f x + _ = f x + _
  congr 1
  let F := fun k u => positiveGenerator M u (positiveEvolutionTerm M u t f k) x
  have hF (k) : IntegrableOn (F k) (Ioo s t) := (hi k x).1
  have hbound (k) : ∀ᵐ u ∂volume.restrict (Ioo s t), |F k u| ≤ B * ((t-s)^k / k.factorial) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hB := (abs_nonneg _).trans (hb x)
    refine (abs_positiveGenerator_le M u (abs_positiveEvolutionTerm_le M hu.2.le hb k) x).trans ?_
    gcongr
    · exact sub_nonneg.mpr hu.2.le
    · exact hu.1.le
  refine (tsum_congr (fun k => (hi k x).2)).trans ?_
  rw [← sum_under_integral hF hb' hbound]
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu =>
    (generator_sum M (hs.trans_lt hu.1) hu.2.le hf hb x).symm

end NestedSampling
