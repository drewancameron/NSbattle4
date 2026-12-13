module

public import MarkedResponse
public import EvidencePositiveEquation

/-! # The signed C1 correction equation and uniform start-time bounds -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d : ℕ} {s t H B : ℝ} {φ : Point d → ℝ}

def markedCorrection (M : Model d) (φ : Point d → ℝ) (s H : ℝ) (x : Point d) : ℝ :=
  markedResponse M φ s H x - r s * φ x

private def weighted (M : Model d) (φ : Point d → ℝ) (s t : ℝ) (x : Point d) : ℝ :=
  r t * positiveEvolution M s t (markedForcing M φ t) x

private theorem correction_weighted (M : Model d) (hs : 0 ≤ s) (hsH : s ≤ H) (x : Point d) :
    markedCorrection M φ s H x = ∫ u in Ioo s H, weighted M φ s u x := by
  rw [markedCorrection, markedResponse_eq_positiveEvolution M φ hs hsH,
    add_sub_cancel_left, intervalIntegral.integral_of_le hsH, integral_Ioc_eq_integral_Ioo]
  rfl

theorem markedCorrection_terminal (M : Model d) (φ : Point d → ℝ) (hH : 0 ≤ H) (x : Point d) :
    markedCorrection M φ H H x = 0 := by simp [correction_weighted M hH le_rfl]

private theorem clock_le (hs : 0 ≤ s) : r s ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)

theorem abs_markedCorrection_le (M : Model d) (bφ : ∀ x, |φ x| ≤ B)
    (hs : 0 ≤ s) (hsH : s ≤ H) (x : Point d) :
    |markedCorrection M φ s H x| ≤ 2*B*H := by
  have hB := (abs_nonneg _).trans (bφ x)
  exact (abs_markedResponse_sub_le M bφ hs hsH x).trans
    (mul_le_mul (mul_le_of_le_one_right (by positivity) (clock_le hs)) (sub_le_self _ hs)
      (sub_nonneg.mpr hsH) (by positivity))

private theorem weighted_bound (M : Model d) (bφ : ∀ x, |φ x| ≤ B)
    (hs : 0 ≤ s) (hst : s ≤ t) (x : Point d) : |weighted M φ s t x| ≤ 2*B := by
  have hB := (abs_nonneg _).trans (bφ x)
  rw [weighted, abs_mul, abs_of_pos (show 0 < r t from Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left
    (abs_positiveEvolution_le_exp M hst (abs_markedForcing_le M bφ t) x)
    (show 0 ≤ r t from (Real.exp_pos _).le)).trans
  rw [mul_left_comm, r, ← Real.exp_add, show -t + (t - s) = -s by ring]
  exact mul_le_of_le_one_right (by positivity) (clock_le hs)

variable (hφ : Measurable φ) (bφ : ∀ x, |φ x| ≤ B)
include hφ bφ

theorem measurable_clampedMarkedCorrection (M : Model d) (hH : 0 ≤ H) :
    Measurable (Function.uncurry (fun s => markedCorrection M φ (max 0 (min s H)) H)) := by
  have ha : Measurable (fun s : ℝ => max 0 (min s H)) :=
    measurable_const.max (measurable_id.min measurable_const)
  exact (boundedBorel_markedResponse M ⟨hφ,B,bφ⟩ ha (fun _ => le_max_left ..)
    (fun _ => max_le hH (min_le_right ..))).meas.sub
      ((Real.measurable_exp.comp (ha.comp measurable_fst).neg).mul (hφ.comp measurable_snd))

private theorem measurable_weighted {A : Type*} [MeasurableSpace A] (M : Model d)
    {p q : A → ℝ} {x : A → Point d} (hp : Measurable p) (hq : Measurable q) (hx : Measurable x) :
    Measurable (fun y => weighted M φ (p y) (q y) (x y)) := by
  unfold weighted
  simp only [← curveEvolution_eq_positiveEvolution]
  have hf : Measurable (Function.uncurry (fun y => markedForcing M φ (q y))) :=
    (boundedBorel_markedForcing M ⟨hφ,B,bφ⟩).meas.comp
      (f := fun p : A × Point d => (q p.1,p.2)) ((hq.comp measurable_fst).prodMk measurable_snd)
  exact (Real.measurable_exp.comp hq.neg).mul (measurable_curveEvolution_param M (a := fun _ => r)
    (Real.measurable_exp.comp measurable_snd.neg) hp hq hx hf)

private theorem weighted_first (M : Model d) (hs : 0 ≤ s) (hst : s ≤ t) (x : Point d) :
    weighted M φ s t x = r t * markedForcing M φ t x +
      ∫ v in Ioo s t, positiveGenerator M v (weighted M φ v t) x := by
  have hf : Measurable (markedForcing M φ t) := by
    simpa only [Function.comp_def,Function.uncurry,id_eq] using
      (boundedBorel_markedForcing M ⟨hφ,B,bφ⟩).meas.comp ((measurable_const (a := t)).prodMk (measurable_id (α := Point d)))
  have he (v : ℝ) : weighted M φ v t =
      fun y => r t * positiveEvolution M v t (markedForcing M φ t) y := rfl
  simp only [he s]
  rw [positiveEvolution_eq_add_integral_first M hs hst hf (abs_markedForcing_le M bφ t),
    mul_add, ← integral_const_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  obtain ⟨μ,hμ,h⟩ := positiveGenerator_measure M (hs.trans_lt hv.1) x
  have hm : Measurable (weighted M φ v t) :=
    measurable_weighted hφ bφ M
      measurable_const measurable_const measurable_id
  have hp : Measurable (positiveEvolution M v t (markedForcing M φ t)) := by
    rw [← curveEvolution_eq_positiveEvolution]
    exact measurable_curveEvolution_param M (a := fun _ => r)
      (Real.measurable_exp.comp measurable_snd.neg) measurable_const measurable_const measurable_id
      (f := fun _ => markedForcing M φ t) (hf.comp measurable_snd)
  dsimp only
  rw [h _ hm _ (weighted_bound M bφ (hs.trans hv.1.le) hv.2.le),
    h _ hp _ (abs_positiveEvolution_le_exp M hv.2.le (abs_markedForcing_le M bφ t)),he,
    integral_const_mul]

omit hφ bφ in
private theorem triangle_swap {C : ℝ} (hC : 0 ≤ C) {A : ℝ → ℝ → ℝ} (hs : 0 ≤ s) (H : ℝ)
    (hm : Measurable (Function.uncurry A))
    (hb : ∀ v u, 0 ≤ v → v ≤ u → |A v u| ≤ C) :
    (∫ u in Ioo s H, ∫ v in Ioo s u, A v u) =
      ∫ v in Ioo s H, ∫ u in Ioo v H, A v u := by
  let ν := volume.restrict (Ioo s H)
  have : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioo]⟩
  let D (v u : ℝ) := if v < u then A v u else 0
  have hmD : Measurable (Function.uncurry D) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd) hm measurable_const
  have hi : Integrable (Function.uncurry D) (ν.prod ν) := by
    apply Integrable.of_bound hmD.aestronglyMeasurable C
    filter_upwards [Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν) |>.ae
      (ae_restrict_mem measurableSet_Ioo)] with p hp
    by_cases h : p.1 < p.2
    · simpa [Function.uncurry,D,h] using hb p.1 p.2 (hs.trans hp.1.le) h.le
    · simp [Function.uncurry,D,h,hC]
  refine Eq.trans ?_ ((integral_integral_swap hi).symm.trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    have he : Iio u ∩ Ioo s H = Ioo s u := by
      ext z
      exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans hu.2⟩⟩
    change _ = ∫ v, (Iio u).indicator (fun v => A v u) v ∂ν
    rw [integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio,he]
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro v hv
    have he : Ioi v ∩ Ioo s H = Ioo v H := by
      ext z
      exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hv.1.trans h.1,h.2⟩⟩
    change (∫ u, (Ioi v).indicator (A v) u ∂ν) = _
    rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,he]

private theorem generator_weighted (M : Model d) (hs : 0 < s) (hsH : s ≤ H) (x : Point d) :
    positiveGenerator M s (markedCorrection M φ s H) x =
      ∫ u in Ioo s H, positiveGenerator M s (weighted M φ s u) x := by
  obtain ⟨μ,hμ,h⟩ := positiveGenerator_measure M hs x
  let F := weighted M φ s
  have hm : Measurable (Function.uncurry F) :=
    measurable_weighted hφ bφ M
      measurable_const measurable_fst measurable_snd
  have : IsFiniteMeasure (volume.restrict (Ioo s H)) := ⟨by simp [Real.volume_Ioo]⟩
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Ioo s H)).prod μ) := by
    apply Integrable.of_bound hm.aestronglyMeasurable (2*B)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioo)] with p hp
    exact weighted_bound M bφ hs.le hp.1.le p.2
  have he : markedCorrection M φ s H = (fun z => ∫ u in Ioo s H, F u z) :=
    funext (correction_weighted M hs.le hsH)
  have hD : Measurable (markedCorrection M φ s H) := by
    rw [he]
    exact hm.stronglyMeasurable.integral_prod_left'.measurable
  rw [h _ hD (2*B*H) (abs_markedCorrection_le M bφ hs.le hsH), he, ← integral_integral_swap hi]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  exact (h (F u) (hm.comp (measurable_const.prodMk measurable_id)) _
    (weighted_bound M bφ hs.le hu.1.le)).symm

private theorem correction_integrable (M : Model d) (hs : 0 ≤ s) (hsH : s ≤ H) (x : Point d) :
    IntegrableOn (fun u => positiveGenerator M u (markedCorrection M φ u H) x) (Ioo s H) := by
  let F := fun u => markedCorrection M φ (max 0 (min u H)) H
  have hm : Measurable (fun u => positiveGenerator M u (F u) x) := by
    simpa only [Function.comp_def,id_eq,F] using
      (measurable_positiveGenerator_family M measurable_id (measurable_clampedMarkedCorrection hφ bφ M
        (hs.trans hsH))).comp (measurable_id.prodMk (measurable_const (a := x)))
  have hi : IntegrableOn (fun u => positiveGenerator M u (F u) x) (Ioo s H) :=
    IntegrableOn.of_bound (by simp [Real.volume_Ioo]) hm.aestronglyMeasurable (2*B*H)
      (ae_of_all _ fun u => abs_positiveGenerator_le M u (abs_markedCorrection_le M bφ
        (le_max_left ..) (max_le (hs.trans hsH) (min_le_right ..))) x)
  apply Integrable.congr hi
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  simp [F,min_eq_left hu.2.le,max_eq_right (hs.trans hu.1.le)]

omit hφ in
private theorem source_bound (M : Model d) (hs : 0 ≤ s) (x : Point d) :
    |r s * markedForcing M φ s x| ≤ 2*B := by
  rw [abs_mul,abs_of_pos (show 0 < r s from Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (clock_le hs)).trans (abs_markedForcing_le M bφ s x)

private theorem source_integrable (M : Model d) (hs : 0 ≤ s) (H : ℝ) (x : Point d) :
    IntegrableOn (fun u => r u * markedForcing M φ u x) (Ioo s H) := by
  have hf : Measurable (fun u => markedForcing M φ u x) := by
    simpa only [Function.comp_def,Function.uncurry,id_eq] using
      (boundedBorel_markedForcing M ⟨hφ,B,bφ⟩).meas.comp (measurable_id.prodMk (measurable_const (a := x)))
  exact IntegrableOn.of_bound (by simp [Real.volume_Ioo])
    ((Real.measurable_exp.comp measurable_id.neg).mul hf).aestronglyMeasurable (2*B)
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => source_bound bφ M (hs.trans hu.1.le) x)

theorem integrableOn_markedCorrectionGenerator (M : Model d) (hH : 0 ≤ H) (x : Point d) :
    IntegrableOn (fun s => r s * markedForcing M φ s x +
      positiveGenerator M s (markedCorrection M φ s H) x) (Ioo 0 H) :=
  (source_integrable hφ bφ M le_rfl H x).add (correction_integrable hφ bφ M le_rfl hH x)

theorem markedCorrection_eq_integral (M : Model d) (hs : 0 ≤ s) (hsH : s ≤ H) (x : Point d) :
    markedCorrection M φ s H x = ∫ u in Ioo s H, r u * markedForcing M φ u x +
      positiveGenerator M u (markedCorrection M φ u H) x := by
  let A := fun (v u : ℝ) => positiveGenerator M v (weighted M φ v u) x
  have hA : Measurable (Function.uncurry A) := by
    have hF : Measurable (Function.uncurry (fun p : ℝ × ℝ => weighted M φ p.1 p.2)) :=
      measurable_weighted hφ bφ M
        (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) measurable_snd
    change Measurable (fun p : ℝ × ℝ => A p.1 p.2)
    simpa only [Function.comp_def,Function.uncurry,id_eq,A] using
      (measurable_positiveGenerator_family M measurable_fst hF).comp
        (measurable_id.prodMk (measurable_const (a := x)))
  have hb (v u) (hv : 0 ≤ v) (hvu : v ≤ u) : |A v u| ≤ 2*B :=
    (abs_positiveGenerator_le M v (weighted_bound M bφ hv hvu) x)
  have hm : Measurable (fun u => weighted M φ s u x) :=
    measurable_weighted hφ bφ M
      measurable_const measurable_id measurable_const
  have hi : IntegrableOn (fun u => weighted M φ s u x) (Ioo s H) :=
    IntegrableOn.of_bound (by simp [Real.volume_Ioo]) hm.aestronglyMeasurable (2*B)
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => weighted_bound M bφ hs hu.1.le x)
  have hS := source_integrable hφ bφ M hs H x
  rw [correction_weighted M hs hsH, integral_add hS (correction_integrable hφ bφ M hs hsH x),
    add_comm, ← sub_eq_iff_eq_add, ← integral_sub hi hS]
  refine Eq.trans ?_ ((triangle_swap (show 0 ≤ 2*B from mul_nonneg (by norm_num) ((abs_nonneg _).trans (bφ x))) hs H hA hb).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    dsimp only
    rw [weighted_first hφ bφ M hs hu.1.le,add_sub_cancel_left]
  · exact setIntegral_congr_fun measurableSet_Ioo fun v hv =>
      (generator_weighted hφ bφ M (hs.trans_lt hv.1) hv.2.le x).symm

theorem markedCorrection_eq_add_integral (M : Model d) (hs : 0 ≤ s) (hst : s ≤ t)
    (htH : t ≤ H) (x : Point d) :
    markedCorrection M φ s H x = markedCorrection M φ t H x +
      ∫ u in Ioo s t, r u * markedForcing M φ u x +
        positiveGenerator M u (markedCorrection M φ u H) x := by
  have hi := (source_integrable hφ bφ M hs H x).add (correction_integrable hφ bφ M hs (hst.trans htH) x)
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mpr
    (hi.mono_set (Ioo_subset_Ioo_right htH))
  have h₂ := (intervalIntegrable_iff_integrableOn_Ioo_of_le htH).mpr
    (hi.mono_set (Ioo_subset_Ioo_left hst))
  rw [markedCorrection_eq_integral hφ bφ M hs (hst.trans htH),
    markedCorrection_eq_integral hφ bφ M (hs.trans hst) htH,add_comm (∫ u in Ioo t H, _)]
  simpa only [intervalIntegral.integral_of_le hst,intervalIntegral.integral_of_le htH,
    intervalIntegral.integral_of_le (hst.trans htH),integral_Ioc_eq_integral_Ioo,Pi.add_apply]
    using (intervalIntegral.integral_add_adjacent_intervals h₁ h₂).symm

theorem abs_markedCorrection_start_sub_le (M : Model d) (hs : 0 ≤ s) (hst : s ≤ t)
    (htH : t ≤ H) (x : Point d) :
    |markedCorrection M φ s H x - markedCorrection M φ t H x| ≤ (2*B+2*B*H)*(t-s) := by
  rw [markedCorrection_eq_add_integral hφ bφ M hs hst htH,add_sub_cancel_left,← Real.norm_eq_abs]
  have hb (u) (hu : u ∈ Ioo s t) :
      ‖r u * markedForcing M φ u x + positiveGenerator M u (markedCorrection M φ u H) x‖ ≤ 2*B+2*B*H := by
    rw [Real.norm_eq_abs]
    exact (abs_add_le ..).trans (add_le_add (source_bound bφ M (hs.trans hu.1.le) x)
      (abs_positiveGenerator_le M u (abs_markedCorrection_le M bφ (hs.trans hu.1.le)
        (hu.2.le.trans htH)) x))
  exact (norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun u => r u * markedForcing M φ u x + positiveGenerator M u (markedCorrection M φ u H) x)
    (s := Ioo s t) (by simp [Real.volume_Ioo]) hb).trans_eq (by
      rw [Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr hst)])

theorem abs_markedResponse_start_sub_le (M : Model d) (hs : 0 ≤ s) (hst : s ≤ t)
    (htH : t ≤ H) (x : Point d) :
    |markedResponse M φ s H x - markedResponse M φ t H x| ≤ (3*B+2*B*H)*(t-s) := by
  have hclock : |r s - r t| ≤ t-s := by
    rw [abs_of_nonneg (sub_nonneg.mpr (show r t ≤ r s from Real.exp_le_exp.mpr
      (neg_le_neg hst))),show r s - r t = r s * (1-Real.exp (s-t)) by
        rw [mul_sub,mul_one,r,r,← Real.exp_add]; ring_nf]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (sub_nonpos.mpr hst))) (clock_le hs)).trans (by linarith [Real.add_one_le_exp (s-t)])
  have hL : |(r s - r t) * φ x| ≤ B*(t-s) := by
    rw [abs_mul,mul_comm]
    exact mul_le_mul (bφ x) hclock (abs_nonneg _) ((abs_nonneg _).trans (bφ x))
  rw [show markedResponse M φ s H x - markedResponse M φ t H x =
      markedCorrection M φ s H x - markedCorrection M φ t H x + (r s - r t)*φ x by
    unfold markedCorrection; ring]
  exact (abs_add_le ..).trans ((add_le_add
    (abs_markedCorrection_start_sub_le hφ bφ M hs hst htH x) hL).trans_eq (by ring))

end NestedSampling
