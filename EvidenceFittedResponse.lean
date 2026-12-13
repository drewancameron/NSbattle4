module

public import EvidenceCurveEvolution

/-! # The scalar evidence response along a fitted mass curve, C1 (39–43) -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d : ℕ} {A : Type*} [MeasurableSpace A]

theorem measurable_evidenceForcingAtMass (M : Model d) :
    Measurable (Function.uncurry (evidenceForcingAtMass M)) := by
  have hL := (EvidenceBounds.likelihood M).meas
  exact Measurable.ite (measurableSet_lt (M.measurable_mass.comp measurable_snd) measurable_fst)
    ((measurable_iterate_attemptTest_joint M M.T hL).sub (hL.comp measurable_snd)) measurable_const

theorem abs_evidenceForcingAtMass_le_one (M : Model d) (a : ℝ) (x : Point d) :
    |evidenceForcingAtMass M a x| ≤ 1 := by
  have hpos (k : ℕ) : 0 ≤ (attemptTest M a)^[k] M.likelihood := by
    induction k with
    | zero => exact fun y => (M.likelihood_pos y).le
    | succ k ih => simpa only [Function.iterate_succ_apply'] using attemptTest_nonneg M a ih
  have hlo : 0 ≤ replacementTest M a M.likelihood x := hpos M.T x
  have hhi := abs_iterate_attemptTest_le M a M.T
    (fun y => (abs_of_pos (M.likelihood_pos y)).trans_le (M.likelihood_le_one y)) x
  change |replacementTest M a M.likelihood x| ≤ 1 at hhi
  rw [abs_of_nonneg hlo] at hhi
  unfold evidenceForcingAtMass cutTest
  split
  · change |replacementTest M a M.likelihood x - M.likelihood x| ≤ 1
    rw [abs_le]
    constructor <;> linarith [M.likelihood_le_one x, M.likelihood_pos x]
  · norm_num

def weightedCurveForcing (M : Model d) (a : ℝ → ℝ) (s u : ℝ) (x : Point d) : ℝ :=
  r u * curveEvolution M a s u (evidenceForcingAtMass M (a u)) x

private theorem measurable_curveMassEval {a : A → ℝ → ℝ}
    (ha : Measurable (Function.uncurry a)) {u : A → ℝ} (hu : Measurable u) :
    Measurable (fun p => a p (u p)) := by
  simpa only [Function.comp_def, Function.uncurry, id_eq] using
    ha.comp (measurable_id.prodMk hu)

private theorem measurable_forcingFamily (M : Model d) {v : A → ℝ} (hv : Measurable v) :
    Measurable (Function.uncurry (fun p => evidenceForcingAtMass M (v p))) := by
  convert (measurable_evidenceForcingAtMass M).comp
    ((hv.comp measurable_fst).prodMk (measurable_snd (β := Point d))) using 1
  funext p
  rfl

theorem measurable_weightedCurveForcing (M : Model d) {a : A → ℝ → ℝ}
    (ha : Measurable (Function.uncurry a)) {s u : A → ℝ} (hs : Measurable s)
    (hu : Measurable u) {x : A → Point d} (hx : Measurable x) :
    Measurable (fun p => weightedCurveForcing M (a p) (s p) (u p) (x p)) := by
  have h := measurable_curveEvolution_param M (a := a) ha hs hu hx
    (f := fun p => evidenceForcingAtMass M (a p (u p)))
    (measurable_forcingFamily M (measurable_curveMassEval ha hu))
  convert (Real.measurable_exp.comp hu.neg).mul h using 1
  funext p
  rfl

theorem abs_weightedCurveForcing_le (M : Model d) (a : ℝ → ℝ) {s u : ℝ}
    (hsu : s ≤ u) (x : Point d) : |weightedCurveForcing M a s u x| ≤ r s := by
  rw [weightedCurveForcing, abs_mul, abs_of_pos (show 0 < r u from Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left (abs_curveEvolution_le_exp M hsu
    (a := a) (abs_evidenceForcingAtMass_le_one M (a u)) x) (show 0 ≤ r u from (Real.exp_pos _).le)).trans_eq
  rw [one_mul, r, r, ← Real.exp_add]
  congr 1
  ring

/-- The conditional mean in C1 (40). All weights use the deterministic
mass clock, including after calibration has changed the kernel thresholds. -/
def curveEvidenceResponse (M : Model d) (a : ℝ → ℝ) (s H : ℝ) (x : Point d) : ℝ :=
  r s * M.likelihood x + ∫ u in Ioo s H, weightedCurveForcing M a s u x

theorem measurable_curveEvidenceResponse_param (M : Model d) {a : A → ℝ → ℝ}
    (ha : Measurable (Function.uncurry a)) {s H : A → ℝ} (hs : Measurable s)
    (hH : Measurable H) {x : A → Point d} (hx : Measurable x) :
    Measurable (fun p => curveEvidenceResponse M (a p) (s p) (H p) (x p)) := by
  let S := {p : A × ℝ | s p.1 < p.2 ∧ p.2 < H p.1}
  have hS : MeasurableSet S := (measurableSet_lt (hs.comp measurable_fst) measurable_snd).inter
    (measurableSet_lt measurable_snd (hH.comp measurable_fst))
  have hc : Measurable (Function.uncurry (fun (p : A × ℝ) => a p.1)) :=
    ha.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hi := ((measurable_weightedCurveForcing M hc (hs.comp measurable_fst) measurable_snd
    (hx.comp measurable_fst)).indicator hS).stronglyMeasurable.integral_prod_right' (ν := volume)
  apply ((Real.measurable_exp.comp hs.neg).mul ((EvidenceBounds.likelihood M).meas.comp hx)).add
  convert hi.measurable using 1
  funext p
  rw [← integral_indicator measurableSet_Ioo]
  rfl

/-- The fitted conditional mean has the same envelope as the true response
in C1 (15–16), including the zero horizon. -/
theorem abs_curveEvidenceResponse_le (M : Model d) {a : ℝ → ℝ} {s H : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ H) (x : Point d) : |curveEvidenceResponse M a s H x| ≤ 1+H := by
  have hr : r s ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  have hL : |r s * M.likelihood x| ≤ 1 := by
    rw [abs_of_pos (mul_pos (show 0 < r s from Real.exp_pos _) (M.likelihood_pos x))]
    exact (mul_le_mul_of_nonneg_right hr (M.likelihood_pos x).le).trans (by simpa using M.likelihood_le_one x)
  unfold curveEvidenceResponse
  apply (abs_add_le ..).trans (add_le_add hL ?_)
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo s H)
    (f := fun u => weightedCurveForcing M a s u x) (by simp [Real.volume_Ioo])
    (fun u hu => abs_weightedCurveForcing_le M a hu.1.le x)
  rw [Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hst)] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hst)).trans (by linarith : 1*(H-s) ≤ H))

theorem curveEvidenceResponse_r (M : Model d) {s H : ℝ} (hs : 0 ≤ s) (hst : s ≤ H) :
    curveEvidenceResponse M r s H = evidenceResponse M s H := by
  funext x
  rw [evidenceResponse_eq_positiveEvolution M hs hst, intervalIntegral.integral_of_le hst,
    integral_Ioc_eq_integral_Ioo, curveEvidenceResponse]
  simp only [weightedCurveForcing, curveEvolution_eq_positiveEvolution]
  rfl

/-- C1 (43) in the scalar evidence coordinate. The estimate holds for every
measurable mass curve and each birth time, including the original initialization. -/
theorem integral_abs_curveEvidenceResponse_sub_le (M : Model d) {a : ℝ → ℝ}
    (hma : Measurable a) {s H δ : ℝ} (hs : 0 ≤ s) (hst : s ≤ H) (hδ : 0 ≤ δ)
    (hcut : ∀ u ∈ Icc s H, a u ∈ Icc 0 1 ∧ |a u - r u| ≤ δ) :
    (∫ x, |curveEvidenceResponse M a s H x - evidenceResponse M s H x| ∂M.prior) ≤
      H * ((2+2*(M.T:ℝ)) + H*(1+2*M.T)) * δ := by
  let K := (2+2*(M.T:ℝ)) + H*(1+2*M.T)
  have hH := hs.trans hst
  have hr (v : ℝ) (hv : 0 ≤ v) : r v ∈ Icc 0 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv)⟩
  have hmeasR : Measurable r := Real.measurable_exp.comp measurable_id.neg
  let D (u : ℝ) (x : Point d) := weightedCurveForcing M a s u x - weightedCurveForcing M r s u x
  have hm (c : ℝ → ℝ) (hc : Measurable c) :
      Measurable (fun p : ℝ × Point d => weightedCurveForcing M c s p.1 p.2) :=
    measurable_weightedCurveForcing M (a := fun _ => c) (hc.comp measurable_snd) measurable_const measurable_fst measurable_snd
  have hmD : Measurable (Function.uncurry D) := (hm a hma).sub (hm r hmeasR)
  have hi (c : ℝ → ℝ) (hc : Measurable c) (x : Point d) :
      IntegrableOn (fun u => weightedCurveForcing M c s u x) (Ioo s H) :=
    IntegrableOn.of_bound (by simp [Real.volume_Ioo])
      ((hm c hc).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (r s)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using abs_weightedCurveForcing_le M c hu.1.le x)
  have hprod : Integrable (Function.uncurry D) ((volume.restrict (Ioo s H)).prod M.prior) := by
    apply Integrable.of_bound hmD.aestronglyMeasurable (r s + r s)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)] with p hp
    exact (abs_sub ..).trans (add_le_add (abs_weightedCurveForcing_le M a hp.1.le p.2)
      (abs_weightedCurveForcing_le M r hp.1.le p.2))
  have htime (u : ℝ) (hu : u ∈ Ioo s H) : (∫ x, |D u x| ∂M.prior) ≤ K * δ := by
    have hu' := Ioo_subset_Icc_self hu
    have hru := hr u (hs.trans hu.1.le)
    have ht := integral_abs_curveEvolution_sub_le M hma hmeasR hu.1.le hδ
      (fun v hv => ⟨(hcut v ⟨hv.1.le,hv.2.le.trans hu.2.le⟩).1, hr v (hs.trans hv.1.le),
                    (hcut v ⟨hv.1.le,hv.2.le.trans hu.2.le⟩).2⟩)
      ((measurable_evidenceForcingAtMass M).comp (measurable_const (a := a u) |>.prodMk measurable_id))
      ((measurable_evidenceForcingAtMass M).comp (measurable_const (a := r u) |>.prodMk measurable_id))
      (abs_evidenceForcingAtMass_le_one M (a u)) (abs_evidenceForcingAtMass_le_one M (r u))
    have hf := (integral_abs_evidenceForcingAtMass_sub_le M (hcut u hu').1 hru).trans
      (mul_le_mul_of_nonneg_left (hcut u hu').2 (by positivity))
    have he : r u * Real.exp (u - s) = r s := by rw [r, r, ← Real.exp_add]; congr 1; ring
    simp only [D, weightedCurveForcing, ← mul_sub, abs_mul,
      abs_of_pos (show 0 < r u from Real.exp_pos _), integral_const_mul]
    apply (mul_le_mul_of_nonneg_left ht hru.1).trans
    rw [← mul_assoc, he, mul_one]
    have hconst : 0 ≤ (1+2*(M.T:ℝ))*δ := by positivity
    have hband := mul_le_mul_of_nonneg_right (show u-s ≤ H by linarith [hu.2]) hconst
    apply (mul_le_mul_of_nonneg_left (add_le_add hf hband) (hr s hs).1).trans
    exact (mul_le_mul_of_nonneg_right (hr s hs).2 (by positivity)).trans_eq (by dsimp [K]; ring)
  rw [← curveEvidenceResponse_r M hs hst]
  simp only [curveEvidenceResponse, add_sub_add_left_eq_sub]
  conv_lhs => arg 2; intro x; rw [← integral_sub (hi a hma x) (hi r hmeasR x)]
  calc
    _ ≤ ∫ x, ∫ u in Ioo s H, |D u x| ∂volume ∂M.prior := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        hprod.norm.integral_prod_right
      exact ae_of_all _ fun x => (norm_integral_le_integral_norm (μ := volume.restrict (Ioo s H))
        (fun u => D u x))
    _ = ∫ u in Ioo s H, ∫ x, |D u x| ∂M.prior := (integral_integral_swap hprod.norm).symm
    _ ≤ ∫ _ in Ioo s H, K*δ := by
      apply integral_mono_ae hprod.norm.integral_prod_left (integrableOn_const (by simp [Real.volume_Ioo]))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using htime u hu
    _ ≤ _ := by
      rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hst), smul_eq_mul]
      have hnonneg : 0 ≤ K*δ := by dsimp [K]; positivity
      exact (mul_le_mul_of_nonneg_right (by linarith : H-s ≤ H) hnonneg).trans_eq (by ring)

end NestedSampling
