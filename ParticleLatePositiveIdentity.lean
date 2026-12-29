module

public import ParticleG3Response
import all ParticleProductRule
import EvidenceCovarianceRegular

/-! # Recovering the mark from the response on an outer mass band

Multiply the signed tail by the reciprocal live mass. Its derivative is
the difference between the response and the ordered walk average, both
restricted to the current strict cut. The terminal correction vanishes
at any position that has already left the cut.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling NestedSampling.EvidenceBounds
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
    {f : Point d → ℝ} {s t H : ℝ}

/-- Signed change of the rescaled correction. -/
def responseChange (s : ℝ) (g : Point d → ℝ) (x : Point d) : ℝ :=
  Real.exp s * (cutTest M (r s) g x - supportedStep S s g x)

private theorem tail_off_cut (hs : 0 ≤ s) (hsH : s ≤ H) (f : Point d → ℝ)
    {x : Point d} (hx : r s ≤ M.mass x) : totalTail S H f s x = 0 := by
  rw [totalTail_eq S hsH]
  refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
  have hz (y : Point d) (hy : r v ≤ M.mass y) : totalForcing S f v y = 0 :=
    ite_eq_right hy.not_gt
  rw [totalIntegrand,backward_eq_zero_of_mass_ge S hs hv.1.le hz x hx,mul_zero]

theorem responseChange_integral (hf : BB f) (ht : 0 ≤ t) (htH : t ≤ H)
    {x : Point d} (hx : r t ≤ M.mass x) :
    (∫ s in Ioo 0 t, responseChange S s (totalCurve S H f s) x) =
      f x - totalCurve S H f 0 x := by
  let A s := totalTail S H f s x
  let F s := totalTailStep S H f s x
  have hi : IntervalIntegrable F volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mpr
      (totalTail_cell S hf.meas hf.bound.choose_spec le_rfl ht htH x).1
  have ha (u) (hu : u ∈ Icc 0 t) : A u = A 0 - ∫ s in 0..u, F s := by
    rw [intervalIntegral.integral_of_le hu.1, integral_Ioc_eq_integral_Ioo]
    have he : A 0 - A u = ∫ s in Ioo 0 u, F s :=
      (totalTail_cell S hf.meas hf.bound.choose_spec le_rfl hu.1 (hu.2.trans htH) x).2
    rw [← he,sub_sub_cancel]
  have h := weighted_product (A := A) (B := fun _ => 1) (G := fun _ => 0) ht hi
    intervalIntegrable_const ha (by simp)
  have hz : A t = 0 := tail_off_cut S ht htH f hx
  simp only [mul_zero,sub_zero,mul_one,one_mul,hz,zero_sub] at h
  have he : -A 0 = f x - totalCurve S H f 0 x := by simp [A,totalTail,r]
  rw [← he,← h]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  simp only [responseChange,A,F,totalTailStep,cutTest]
  split
  · unfold totalTail
    ring
  · rw [tail_off_cut S hu.1.le (hu.2.le.trans htH) f (le_of_not_gt ‹_›)]
    ring

/-- Joint integrability on every finite prefix. -/
theorem responseChange_integrable (hf : BB f) (ht : 0 ≤ t) (htH : t ≤ H) :
    Integrable (fun p : ℝ × Point d => responseChange S p.1 (totalCurve S H f p.1) p.2)
      ((volume.restrict (Ioo 0 t)).prod M.prior) := by
  let u (s : ℝ) := max 0 (min s t)
  have hu : Continuous u := continuous_const.max (continuous_id.min continuous_const)
  have hs (s) : u s ∈ Icc 0 H := ⟨le_max_left ..,(max_le ht (min_le_right ..)).trans htH⟩
  let A (s : ℝ) := totalCurve S H f (u s)
  obtain ⟨hm,⟨B,hB⟩,hc⟩ := totalCurve_regular S (H := H) ⟨ht.trans htH,le_rfl⟩
    hf.meas hf.bound.choose_spec
  have ha (x) : Continuous (fun s => A s x) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    refine Metric.continuousAt_iff.mpr fun ε hε => ?_
    obtain ⟨δ,hδ,h⟩ := hc _ (half_pos hε)
    obtain ⟨η,hη,he⟩ := Metric.continuousAt_iff.mp (hu.continuousAt (x := s)) δ hδ
    refine ⟨η,hη,fun {v} hv => ?_⟩
    rw [Real.dist_eq]
    exact (h _ (hs v) _ (hs s) (he hv) x).trans_lt (half_lt_self hε)
  have hA : BB (Function.uncurry A) :=
    ⟨measurable_uncurry_of_continuous_of_measurable ha (fun s => hm _ (hs s)), B,
      fun p => hB _ (hs p.1) p.2⟩
  have hE : BB (fun p : ℝ × Point d => Real.exp (u p.1)) :=
    ⟨Real.measurable_exp.comp (hu.measurable.comp measurable_fst), Real.exp H,
      fun p => (abs_of_pos (Real.exp_pos _)).trans_le (Real.exp_le_exp.mpr (hs p.1).2)⟩
  obtain ⟨hm',C,hC⟩ := hE.mul ((hA.cut M hu.measurable).sub (bb_step S hu.measurable hA))
  apply (Integrable.of_bound hm'.aestronglyMeasurable C (ae_of_all _ hC)).congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
    with p hp
  simp only [responseChange,A,u,min_eq_left hp.2.le,max_eq_right hp.1.le,Function.uncurry]

end ParticleReview.Shrinking
