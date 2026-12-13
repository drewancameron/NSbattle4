module

public import EvidenceCovarianceRegular
public import BackwardNoiseMoment
public import KernelComparison

/-! # The physical evidence response in G5.61 -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace NestedSampling
variable {d : ℕ}

/-- Signed forcing for the full constrained walk. The gate uses the physical mass. -/
def markedForcing (M : Model d) (h : Point d → ℝ) (u : ℝ) : Point d → ℝ :=
  cutTest M (r u) (fun y => replacementTest M (r u) h y - h y)

/-- G5.61 response for a signed observable, including initialization at zero. -/
def markedResponse (M : Model d) (h : Point d → ℝ) (s t : ℝ) (x : Point d) : ℝ :=
  r s * h x + ∫ u in s..t, r u * backward M s u (markedForcing M h u) x

/-- The change of likelihood under the full constrained walk at time `u`,
restricted to seeds strictly inside its likelihood contour (G5.61). -/
def evidenceForcing (M : Model d) (u : ℝ) : Point d → ℝ :=
  cutTest M (r u) (fun y => replacementTest M (r u) M.likelihood y - M.likelihood y)

/-- Backward weight of a birth at time `s` in completed evidence at time `t`.
At `s = 0` this is also the weight of an initial prior draw. -/
def evidenceResponse (M : Model d) (s t : ℝ) (x : Point d) : ℝ :=
  r s * M.likelihood x + ∫ u in s..t, r u * backward M s u (evidenceForcing M u) x

open EvidenceBounds

theorem abs_markedForcing_le (M : Model d) {h : Point d → ℝ} {B : ℝ}
    (hb : ∀ x, |h x| ≤ B) (u : ℝ) (x : Point d) : |markedForcing M h u x| ≤ 2 * B := by
  unfold markedForcing cutTest
  split
  · rw [two_mul]
    exact (abs_sub ..).trans (add_le_add (abs_iterate_attemptTest_le M _ M.T hb x) (hb x))
  · rw [abs_zero]
    exact mul_nonneg (by norm_num) ((abs_nonneg _).trans (hb x))

theorem boundedBorel_markedForcing (M : Model d) {φ : Point d → ℝ} (hL : BB φ) :
    BB (Function.uncurry (markedForcing M φ)) := by
  obtain ⟨C,hC⟩ := hL.bound
  have hP : BB (fun p : ℝ × Point d => replacementTest M (r p.1) φ p.2) := by
    refine ⟨(measurable_iterate_attemptTest_joint M M.T hL.meas).comp
      ((Real.measurable_exp.comp measurable_fst.neg).prodMk measurable_snd), C, fun p => ?_⟩
    exact abs_iterate_attemptTest_le M _ M.T hC p.2
  exact (hP.sub (hL.comp measurable_snd)).cut M measurable_id

theorem boundedBorel_evidenceForcing (M : Model d) :
    BB (Function.uncurry (evidenceForcing M)) :=
  boundedBorel_markedForcing M (likelihood M)

private theorem boundedBorel_r {A : Type*} [MeasurableSpace A] {s : A → ℝ}
    (hs : Measurable s) (h0 : ∀ y, 0 ≤ s y) : BB (fun y => r (s y)) := by
  refine ⟨Real.measurable_exp.comp hs.neg, 1, fun y => ?_⟩
  exact (abs_of_pos (Real.exp_pos _)).trans_le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h0 y)))

private theorem boundedBorel_responseIntegrand {A : Type*} [MeasurableSpace A]
    (M : Model d) {φ : Point d → ℝ} (hφ : BB φ) {s u : A → ℝ} (hs : Measurable s) (hu : Measurable u)
    (hs0 : ∀ y, 0 ≤ s y) (hu0 : ∀ y, 0 ≤ u y) {H : ℝ} (huH : ∀ y, u y ≤ H) :
    BB (fun p : A × Point d =>
      r (u p.1) * backward M (s p.1) (u p.1) (markedForcing M φ (u p.1)) p.2) := by
  obtain ⟨m,hm⟩ := M.minimum_zero
  let f (a : A) := markedForcing M φ (u a)
  have hf : BB (Function.uncurry f) := (boundedBorel_markedForcing M hφ).comp
    (g := fun p : A × Point d => (u p.1,p.2)) ((hu.comp measurable_fst).prodMk measurable_snd)
  have hU := EvidenceBounds.response (A := A) M hm (fun a f _ _ => M.tau_eq_massAngularTrace hm a f) hs hu hs0 huH
    (f := f) hf
  exact ((boundedBorel_r hu hu0).comp (measurable_fst (β := Point d))).mul hU

theorem intervalIntegrable_markedForcing_response (M : Model d) {φ : Point d → ℝ} (hφ : BB φ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (x : Point d) :
    IntervalIntegrable (fun u => r u * backward M s u (markedForcing M φ u) x) volume s t := by
  let u (v : ℝ) := max 0 (min t v)
  have hu : Measurable u := measurable_const.max (measurable_const.min measurable_id)
  have h := (boundedBorel_responseIntegrand M hφ (s := fun _ : ℝ => s) measurable_const hu
    (fun _ => hs) (fun _ => le_max_left _ _) (fun v => max_le (hs.trans hst) (min_le_left t v))).comp
      (measurable_id.prodMk (measurable_const (a := x)))
  obtain ⟨C,hC⟩ := h.bound
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mpr
  apply IntegrableOn.congr_fun (IntegrableOn.of_bound (by simp [Real.volume_Ioo]) h.meas.aestronglyMeasurable C
    (ae_of_all _ hC)) _ measurableSet_Ioo
  intro v hv
  simp only [u, id_eq, min_eq_right hv.2.le, max_eq_right (hs.trans hv.1.le)]

/-- Joint bounded Borel regularity of G5.61 on the closed birth-time interval. -/
theorem boundedBorel_markedResponse {A : Type*} [MeasurableSpace A]
    (M : Model d) {φ : Point d → ℝ} (hφ : BB φ) {t : ℝ} {s : A → ℝ} (hs : Measurable s) (h0 : ∀ a, 0 ≤ s a)
    (ht : ∀ a, s a ≤ t) : BB (fun p : A × Point d => markedResponse M φ (s p.1) t p.2) := by
  let u (p : (A × Point d) × ℝ) := max 0 (min t p.2)
  have hu : Measurable u := measurable_const.max (measurable_const.min measurable_snd)
  have h := boundedBorel_responseIntegrand M hφ (hs.comp (measurable_fst.comp measurable_fst)) hu
    (fun p => h0 p.1.1) (fun p => le_max_left _ _) (fun p => max_le_max le_rfl (min_le_left t p.2))
  let S := {p : (A × Point d) × ℝ | p.2 ∈ Ioo (s p.1.1) t}
  have hS : MeasurableSet S := (measurableSet_lt (hs.comp (measurable_fst.comp measurable_fst))
    measurable_snd).inter (measurableSet_lt measurable_snd measurable_const)
  have hI := ((h.comp (measurable_id.prodMk (measurable_snd.comp measurable_fst))).mask hS).integral
    (volume.restrict (Ioo (0:ℝ) t))
  apply ((boundedBorel_r hs h0).comp measurable_fst |>.mul (hφ.comp measurable_snd)).add
  convert hI using 1
  funext p
  change (∫ v in s p.1..t, _) = ∫ v in Ioo 0 t, (Ioo (s p.1) t).indicator
    (fun v => r (u (p,v)) * backward M (s p.1) (u (p,v)) (markedForcing M φ (u (p,v))) p.2) v
  rw [intervalIntegral.integral_of_le (ht _), integral_Ioc_eq_integral_Ioo,
    setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo (h0 p.1) le_rfl)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  simp [u, min_eq_right hv.2.le, max_eq_right ((h0 p.1).trans hv.1.le)]

theorem intervalIntegrable_evidenceForcing_response (M : Model d) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (x : Point d) :
    IntervalIntegrable (fun u => r u * backward M s u (evidenceForcing M u) x) volume s t :=
  intervalIntegrable_markedForcing_response M (likelihood M) hs hst x

theorem boundedBorel_evidenceResponse {A : Type*} [MeasurableSpace A]
    (M : Model d) {t : ℝ} {s : A → ℝ} (hs : Measurable s) (h0 : ∀ a, 0 ≤ s a)
    (ht : ∀ a, s a ≤ t) : BB (fun p : A × Point d => evidenceResponse M (s p.1) t p.2) :=
  boundedBorel_markedResponse M (likelihood M) hs h0 ht

end NestedSampling
