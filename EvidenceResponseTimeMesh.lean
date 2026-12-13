module

public import EvidencePositiveEquation

/-! # Start-time stability for the scalar C1 response

The correction in C1 (39–40) solves a backward integral equation. Its
pointwise increment estimate is uniform in the seed position, even though
the generator contains a discontinuous cut.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d : ℕ} {s t H : ℝ}

def evidenceCorrection (M : Model d) (s H : ℝ) (x : Point d) : ℝ :=
  evidenceResponse M s H x - r s * M.likelihood x

private theorem correction_weighted (M : Model d) (hs : 0 ≤ s) (hsH : s ≤ H) (x : Point d) :
    evidenceCorrection M s H x = ∫ u in Ioo s H, weightedCurveForcing M r s u x := by
  rw [evidenceCorrection, ← curveEvidenceResponse_r M hs hsH, curveEvidenceResponse,
    add_sub_cancel_left]

theorem evidenceCorrection_terminal (M : Model d) (hH : 0 ≤ H) (x : Point d) :
    evidenceCorrection M H H x = 0 := by simp [correction_weighted M hH le_rfl]

private theorem clock_le (hs : 0 ≤ s) : r s ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)

theorem abs_evidenceCorrection_le (M : Model d) (hs : 0 ≤ s) (hsH : s ≤ H) (x : Point d) :
    |evidenceCorrection M s H x| ≤ H :=
  (abs_evidenceResponse_sub_le_sharp M hs hsH x).trans
    ((mul_le_mul_of_nonneg_right (clock_le hs) (sub_nonneg.mpr hsH)).trans (by linarith))

theorem measurable_clampedEvidenceCorrection (M : Model d) (hH : 0 ≤ H) :
    Measurable (Function.uncurry (fun s => evidenceCorrection M (max 0 (min s H)) H)) := by
  let a (p : ℝ × Point d) := max 0 (min p.1 H)
  have ha : Measurable a := measurable_const.max (measurable_fst.min measurable_const)
  have he (p) := curveEvidenceResponse_r M (show 0 ≤ a p from le_max_left ..)
    (max_le hH (min_le_right ..))
  convert (measurable_curveEvidenceResponse_param M (a := fun _ => r)
    (Real.measurable_exp.comp measurable_snd.neg) ha (measurable_const (a := H))
    measurable_snd).sub ((Real.measurable_exp.comp ha.neg).mul
      ((EvidenceBounds.likelihood M).meas.comp measurable_snd)) using 1
  funext p
  simp only [Pi.sub_apply]
  rw [he]
  rfl

private theorem weighted_first (M : Model d) (hs : 0 ≤ s) (hst : s ≤ t) (x : Point d) :
    weightedCurveForcing M r s t x = r t * evidenceForcing M t x +
      ∫ v in Ioo s t, positiveGenerator M v (weightedCurveForcing M r v t) x := by
  have hf : Measurable (evidenceForcing M t) := by
    simpa only [Function.comp_def,Function.uncurry,id_eq] using
      (boundedBorel_evidenceForcing M).meas.comp ((measurable_const (a := t)).prodMk (measurable_id (α := Point d)))
  have he (v : ℝ) : weightedCurveForcing M r v t =
      fun y => r t * positiveEvolution M v t (evidenceForcing M t) y := by
    funext y
    rw [weightedCurveForcing,curveEvolution_eq_positiveEvolution]
    rfl
  simp only [he s]
  rw [positiveEvolution_eq_add_integral_first M hs hst hf (abs_evidenceForcing_le_one M t),
    mul_add, ← integral_const_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  obtain ⟨μ,hμ,h⟩ := positiveGenerator_measure M (hs.trans_lt hv.1) x
  have hm : Measurable (weightedCurveForcing M r v t) :=
    measurable_weightedCurveForcing M (a := fun _ => r) (Real.measurable_exp.comp measurable_snd.neg)
      measurable_const measurable_const measurable_id
  have hp : Measurable (positiveEvolution M v t (evidenceForcing M t)) := by
    rw [← curveEvolution_eq_positiveEvolution]
    exact measurable_curveEvolution_param M (a := fun _ => r)
      (Real.measurable_exp.comp measurable_snd.neg) measurable_const measurable_const measurable_id
      (f := fun _ => evidenceForcing M t) (hf.comp measurable_snd)
  dsimp only
  rw [h _ hm _ (abs_weightedCurveForcing_le M r hv.2.le),
    h _ hp _ (abs_positiveEvolution_le_exp M hv.2.le (abs_evidenceForcing_le_one M t)),he,
    integral_const_mul]

private theorem triangle_swap {A : ℝ → ℝ → ℝ} (hs : 0 ≤ s) (H : ℝ)
    (hm : Measurable (Function.uncurry A))
    (hb : ∀ v u, 0 ≤ v → v ≤ u → |A v u| ≤ 1) :
    (∫ u in Ioo s H, ∫ v in Ioo s u, A v u) =
      ∫ v in Ioo s H, ∫ u in Ioo v H, A v u := by
  let ν := volume.restrict (Ioo s H)
  have : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioo]⟩
  let D (v u : ℝ) := if v < u then A v u else 0
  have hmD : Measurable (Function.uncurry D) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd) hm measurable_const
  have hi : Integrable (Function.uncurry D) (ν.prod ν) := by
    apply Integrable.of_bound hmD.aestronglyMeasurable 1
    filter_upwards [Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν) |>.ae
      (ae_restrict_mem measurableSet_Ioo)] with p hp
    by_cases h : p.1 < p.2
    · simpa [Function.uncurry,D,h] using hb p.1 p.2 (hs.trans hp.1.le) h.le
    · simp [Function.uncurry,D,h]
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
    positiveGenerator M s (evidenceCorrection M s H) x =
      ∫ u in Ioo s H, positiveGenerator M s (weightedCurveForcing M r s u) x := by
  obtain ⟨μ,hμ,h⟩ := positiveGenerator_measure M hs x
  let F := weightedCurveForcing M r s
  have hm : Measurable (Function.uncurry F) :=
    measurable_weightedCurveForcing M (a := fun _ => r) (Real.measurable_exp.comp measurable_snd.neg)
      measurable_const measurable_fst measurable_snd
  have : IsFiniteMeasure (volume.restrict (Ioo s H)) := ⟨by simp [Real.volume_Ioo]⟩
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Ioo s H)).prod μ) := by
    apply Integrable.of_bound hm.aestronglyMeasurable (r s)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioo)] with p hp
    exact abs_weightedCurveForcing_le M r hp.1.le p.2
  have he : evidenceCorrection M s H = (fun z => ∫ u in Ioo s H, F u z) :=
    funext (correction_weighted M hs.le hsH)
  have hD : Measurable (evidenceCorrection M s H) := by
    rw [he]
    exact hm.stronglyMeasurable.integral_prod_left'.measurable
  rw [h _ hD H (abs_evidenceCorrection_le M hs.le hsH), he, ← integral_integral_swap hi]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  exact (h (F u) (hm.comp (measurable_const.prodMk measurable_id)) _
    (abs_weightedCurveForcing_le M r hu.1.le)).symm

private theorem correction_integrable (M : Model d) (hs : 0 ≤ s) (hsH : s ≤ H) (x : Point d) :
    IntegrableOn (fun u => positiveGenerator M u (evidenceCorrection M u H) x) (Ioo s H) := by
  let F := fun u => evidenceCorrection M (max 0 (min u H)) H
  have hm : Measurable (fun u => positiveGenerator M u (F u) x) := by
    simpa only [Function.comp_def,id_eq,F] using
      (measurable_positiveGenerator_family M measurable_id (measurable_clampedEvidenceCorrection M
        (hs.trans hsH))).comp (measurable_id.prodMk (measurable_const (a := x)))
  have hi : IntegrableOn (fun u => positiveGenerator M u (F u) x) (Ioo s H) :=
    IntegrableOn.of_bound (by simp [Real.volume_Ioo]) hm.aestronglyMeasurable H
      (ae_of_all _ fun u => abs_positiveGenerator_le M u (abs_evidenceCorrection_le M
        (le_max_left ..) (max_le (hs.trans hsH) (min_le_right ..))) x)
  apply Integrable.congr hi
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  simp [F,min_eq_left hu.2.le,max_eq_right (hs.trans hu.1.le)]

private theorem source_bound (M : Model d) (hs : 0 ≤ s) (x : Point d) :
    |r s * evidenceForcing M s x| ≤ 1 := by
  rw [abs_mul,abs_of_pos (show 0 < r s from Real.exp_pos _)]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (abs_evidenceForcing_le_one M s x)).trans
    (clock_le hs)

private theorem source_integrable (M : Model d) (hs : 0 ≤ s) (H : ℝ) (x : Point d) :
    IntegrableOn (fun u => r u * evidenceForcing M u x) (Ioo s H) := by
  have hf : Measurable (fun u => evidenceForcing M u x) := by
    simpa only [Function.comp_def,Function.uncurry,id_eq] using
      (boundedBorel_evidenceForcing M).meas.comp (measurable_id.prodMk (measurable_const (a := x)))
  exact IntegrableOn.of_bound (by simp [Real.volume_Ioo])
    ((Real.measurable_exp.comp measurable_id.neg).mul hf).aestronglyMeasurable 1
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => source_bound M (hs.trans hu.1.le) x)

theorem integrableOn_evidenceCorrectionGenerator (M : Model d) (hH : 0 ≤ H) (x : Point d) :
    IntegrableOn (fun s => r s * evidenceForcing M s x +
      positiveGenerator M s (evidenceCorrection M s H) x) (Ioo 0 H) :=
  (source_integrable M le_rfl H x).add (correction_integrable M le_rfl hH x)

theorem evidenceCorrection_eq_integral (M : Model d) (hs : 0 ≤ s) (hsH : s ≤ H) (x : Point d) :
    evidenceCorrection M s H x = ∫ u in Ioo s H, r u * evidenceForcing M u x +
      positiveGenerator M u (evidenceCorrection M u H) x := by
  let A := fun (v u : ℝ) => positiveGenerator M v (weightedCurveForcing M r v u) x
  have hA : Measurable (Function.uncurry A) := by
    have hF : Measurable (Function.uncurry (fun p : ℝ × ℝ => weightedCurveForcing M r p.1 p.2)) :=
      measurable_weightedCurveForcing M (a := fun _ => r) (Real.measurable_exp.comp measurable_snd.neg)
        (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) measurable_snd
    change Measurable (fun p : ℝ × ℝ => A p.1 p.2)
    simpa only [Function.comp_def,Function.uncurry,id_eq,A] using
      (measurable_positiveGenerator_family M measurable_fst hF).comp
        (measurable_id.prodMk (measurable_const (a := x)))
  have hb (v u) (hv : 0 ≤ v) (hvu : v ≤ u) : |A v u| ≤ 1 :=
    (abs_positiveGenerator_le M v (abs_weightedCurveForcing_le M r hvu) x).trans (clock_le hv)
  have hm : Measurable (fun u => weightedCurveForcing M r s u x) :=
    measurable_weightedCurveForcing M (a := fun _ => r) (Real.measurable_exp.comp measurable_snd.neg)
      measurable_const measurable_id measurable_const
  have hi : IntegrableOn (fun u => weightedCurveForcing M r s u x) (Ioo s H) :=
    IntegrableOn.of_bound (by simp [Real.volume_Ioo]) hm.aestronglyMeasurable (r s)
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => abs_weightedCurveForcing_le M r hu.1.le x)
  have hS := source_integrable M hs H x
  rw [correction_weighted M hs hsH, integral_add hS (correction_integrable M hs hsH x),
    add_comm, ← sub_eq_iff_eq_add, ← integral_sub hi hS]
  refine Eq.trans ?_ ((triangle_swap hs H hA hb).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    dsimp only
    rw [weighted_first M hs hu.1.le,add_sub_cancel_left]
  · exact setIntegral_congr_fun measurableSet_Ioo fun v hv =>
      (generator_weighted M (hs.trans_lt hv.1) hv.2.le x).symm

theorem evidenceCorrection_eq_add_integral (M : Model d) (hs : 0 ≤ s) (hst : s ≤ t)
    (htH : t ≤ H) (x : Point d) :
    evidenceCorrection M s H x = evidenceCorrection M t H x +
      ∫ u in Ioo s t, r u * evidenceForcing M u x +
        positiveGenerator M u (evidenceCorrection M u H) x := by
  have hi := (source_integrable M hs H x).add (correction_integrable M hs (hst.trans htH) x)
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mpr
    (hi.mono_set (Ioo_subset_Ioo_right htH))
  have h₂ := (intervalIntegrable_iff_integrableOn_Ioo_of_le htH).mpr
    (hi.mono_set (Ioo_subset_Ioo_left hst))
  rw [evidenceCorrection_eq_integral M hs (hst.trans htH),
    evidenceCorrection_eq_integral M (hs.trans hst) htH,add_comm (∫ u in Ioo t H, _)]
  simpa only [intervalIntegral.integral_of_le hst,intervalIntegral.integral_of_le htH,
    intervalIntegral.integral_of_le (hst.trans htH),integral_Ioc_eq_integral_Ioo,Pi.add_apply]
    using (intervalIntegral.integral_add_adjacent_intervals h₁ h₂).symm

theorem abs_evidenceCorrection_start_sub_le (M : Model d) (hs : 0 ≤ s) (hst : s ≤ t)
    (htH : t ≤ H) (x : Point d) :
    |evidenceCorrection M s H x - evidenceCorrection M t H x| ≤ (1+H)*(t-s) := by
  rw [evidenceCorrection_eq_add_integral M hs hst htH,add_sub_cancel_left,← Real.norm_eq_abs]
  have hb (u) (hu : u ∈ Ioo s t) :
      ‖r u * evidenceForcing M u x + positiveGenerator M u (evidenceCorrection M u H) x‖ ≤ 1+H := by
    rw [Real.norm_eq_abs]
    exact (abs_add_le ..).trans (add_le_add (source_bound M (hs.trans hu.1.le) x)
      (abs_positiveGenerator_le M u (abs_evidenceCorrection_le M (hs.trans hu.1.le)
        (hu.2.le.trans htH)) x))
  exact (norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun u => r u * evidenceForcing M u x + positiveGenerator M u (evidenceCorrection M u H) x)
    (s := Ioo s t) (by simp [Real.volume_Ioo]) hb).trans_eq (by
      rw [Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr hst)])

theorem abs_evidenceResponse_start_sub_le (M : Model d) (hs : 0 ≤ s) (hst : s ≤ t)
    (htH : t ≤ H) (x : Point d) :
    |evidenceResponse M s H x - evidenceResponse M t H x| ≤ (2+H)*(t-s) := by
  have hclock : |r s - r t| ≤ t-s := by
    rw [abs_of_nonneg (sub_nonneg.mpr (show r t ≤ r s from Real.exp_le_exp.mpr
      (neg_le_neg hst))),show r s - r t = r s * (1-Real.exp (s-t)) by
        rw [mul_sub,mul_one,r,r,← Real.exp_add]; ring_nf]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (sub_nonpos.mpr hst))) (clock_le hs)).trans (by linarith [Real.add_one_le_exp (s-t)])
  have hL : |(r s - r t) * M.likelihood x| ≤ t-s := by
    rw [abs_mul,abs_of_pos (M.likelihood_pos x)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (M.likelihood_le_one x)).trans hclock
  rw [show evidenceResponse M s H x - evidenceResponse M t H x =
      evidenceCorrection M s H x - evidenceCorrection M t H x + (r s - r t)*M.likelihood x by
    unfold evidenceCorrection; ring]
  exact (abs_add_le ..).trans ((add_le_add
    (abs_evidenceCorrection_start_sub_le M hs hst htH x) hL).trans_eq (by ring))

end NestedSampling
