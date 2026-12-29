module

public import ParticleTimeTravelMotionLower
public import ParticleTimeTravelKernel
import all KernelInvariance

/-! # Accepted mass near an ancestral site

Metropolis acceptance from an arbitrary current site can be charged to
direct acceptance from the root. On a fixed ball the Gaussian density
comparison costs an exponential in the squared radius.
-/

@[expose] public section
noncomputable section
open MeasureTheory Metric Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

theorem time_motion_ratio (x y r : Point d) :
    massAcceptance M 1 x y ≤ (1 + M.p r / M.p x) * massAcceptance M 1 r y := by
  have hp := M.p_pos x
  have hr := M.p_pos r
  have hy := M.p_pos y
  unfold massAcceptance
  split
  · rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ((min_le_left ..).trans ?_) ((min_le_right ..).trans ?_)
    · rw [mul_one]
      exact le_add_of_nonneg_right (by positivity)
    rw [add_mul,one_mul,show M.p r / M.p x * (M.p y / M.p r) = M.p y / M.p x by field_simp]
    exact le_add_of_nonneg_left (by positivity)
  simp

private theorem motion_near_volume {A : Set (Point d)} (hm : MeasurableSet A)
    (r : Point d) (R : ℝ) :
    Integrable ((A ∩ closedBall r R).indicator (massAcceptance M 1 r)) volume := by
  have hi : Measurable (massAcceptance M 1 r) :=
    measurable_massAcceptance M 1 measurable_const measurable_id
  apply (integrable_indicator_iff (hm.inter measurableSet_closedBall)).mpr
  have hf : volume (A ∩ closedBall r R) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right (measure_closedBall_lt_top.ne)
  apply (integrableOn_const (C := (1:ℝ)) hf).mono_nonneg hi.aestronglyMeasurable
  · exact ae_of_all _ fun _ => (massAcceptance_mem_Icc ..).1
  · exact ae_of_all _ fun _ => (massAcceptance_mem_Icc ..).2

/-- The comparison is uniform in the root, current site and target set. -/
theorem time_motion_near :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (R : ℝ), 0 ≤ R → ∀ (r x : Point d)
      (A : Set (Point d)), MeasurableSet A →
      timeTravelAccept M x (A ∩ closedBall r R) ≤
        (1 + M.p r / M.p x) * (c * exp (C*R^2) * timeTravelAccept M r A) := by
  obtain ⟨a,C,ha,hC,hl⟩ := time_motion_lower M
  let Q := (M.toSamplerData.proposalDensityBound:ℝ)
  have hQ : 0 ≤ Q := NNReal.coe_nonneg _
  refine ⟨(Q+1)/a,C,by positivity,hC,fun R hR r x A hA => ?_⟩
  let B := A ∩ closedBall r R
  let f := B.indicator (massAcceptance M 1 r)
  have hB : MeasurableSet B := hA.inter measurableSet_closedBall
  have hm : Measurable f :=
    (measurable_massAcceptance M 1 measurable_const measurable_id).indicator hB
  have hp : ∀ y, 0 ≤ f y := indicator_nonneg fun _ _ => (massAcceptance_mem_Icc ..).1
  have hi : Integrable f volume := motion_near_volume M hA r R
  have he : a * exp (-(C*R^2)) * (∫ y, f y) ≤ timeTravelAccept M r A := by
    refine (hl r R hR f hm hp hi ?_).trans ?_
    · intro y hy
      apply indicator_of_notMem
      intro h
      exact hy.not_ge (by simpa only [mem_closedBall,dist_eq_norm] using h.2)
    refine integral_mono (integrable_timeTravelAccept M r hB)
      (integrable_timeTravelAccept M r hA) fun g => ?_
    unfold f
    by_cases h : r+g ∈ B
    · simp only [indicator_of_mem h,indicator_of_mem h.1,le_refl]
    rw [indicator_of_notMem h]
    exact indicator_nonneg (fun _ _ => (massAcceptance_mem_Icc ..).1) _
  let t := 1 + M.p r / M.p x
  have ht : 0 ≤ t := add_nonneg zero_le_one (div_nonneg (M.p_pos r).le (M.p_pos x).le)
  calc
    _ ≤ ∫ g, t * f (x+g) ∂M.proposal := by
      have hi' : Integrable (fun g => f (x+g)) M.proposal := by
        refine Integrable.of_bound (hm.comp (measurable_const_add x)).aestronglyMeasurable 1
          (ae_of_all _ fun g => ?_)
        rw [Real.norm_eq_abs,abs_of_nonneg (hp _)]
        by_cases h : x+g ∈ B
        · rw [show f (x+g) = _ from indicator_of_mem h _]
          exact (massAcceptance_mem_Icc ..).2
        simpa only [f,indicator_of_notMem h] using (show (0:ℝ) ≤ 1 from zero_le_one)
      refine integral_mono (integrable_timeTravelAccept M x hB) (hi'.const_mul t) fun g => ?_
      change B.indicator (massAcceptance M 1 x) (x+g) ≤ t * f (x+g)
      by_cases h : x+g ∈ B
      · simp only [f,indicator_of_mem h]
        exact time_motion_ratio M x _ r
      simp only [f,indicator_of_notMem h,mul_zero,le_refl]
    _ ≤ t * (Q * ∫ y, f y) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (M.toSamplerData.integral_translated_proposal_le hm hp hi x) ht
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ ht
      have hq : 0 ≤ (Q+1)/a * exp (C*R^2) := by positivity
      refine le_trans ?_ (mul_le_mul_of_nonneg_left he hq)
      rw [exp_neg]
      have ha' : (Q+1)/a * exp (C*R^2) *
          (a * (exp (C*R^2))⁻¹ * (∫ y, f y)) = (Q+1) * ∫ y, f y := by
        field_simp
      rw [ha']
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (integral_nonneg hp)

end ParticleReview.Shrinking
