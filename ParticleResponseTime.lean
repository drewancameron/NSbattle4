module

public import ParticleResponse

/-! # Starting-time modulus of the completed-total response -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {g : Point d → ℝ} {C s u t H : ℝ}

theorem totalCurve_eq (hst : s ≤ t) (g : Point d → ℝ) (x : Point d) :
    totalCurve S t g s x = r s * g x + ∫ v in Ioo s t, totalIntegrand S g s v x := by
  unfold totalCurve
  rw [min_eq_left hst]
  rfl

theorem totalCurve_const (hts : t ≤ s) (g : Point d → ℝ) (x : Point d) :
    totalCurve S t g s x = r t * g x := by
  simp [totalCurve, min_eq_right hts]

theorem measurable_totalCurve (hg : Measurable g) (hs : 0 ≤ s) (hst : s ≤ t) :
    Measurable (totalCurve S t g s) := by
  simp_rw [show totalCurve S t g s = _ from funext (totalCurve_eq S hst g)]
  exact (hg.const_mul _).add
    (measurable_totalIntegrand S hg hs).stronglyMeasurable.integral_prod_left'.measurable

theorem abs_totalCurve_le (hb : ∀ x, |g x| ≤ C) (hs : 0 ≤ s) (hst : s ≤ t) (x : Point d) :
    |totalCurve S t g s x| ≤ C + 2*C*Real.exp (2*t)*t := by
  have hC := (abs_nonneg _).trans (hb x)
  have hr : r s ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  rw [totalCurve_eq S hst]
  apply (abs_add_le ..).trans
  apply add_le_add
  · rw [abs_mul, abs_of_pos (show 0 < r s from Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans (hb x)
  · apply (norm_setIntegral_le_of_norm_le_const (f := fun v => totalIntegrand S g s v x)
      (s := Ioo s t) (μ := volume) (C := 2*C*Real.exp (2*t)) (by simp [Real.volume_Ioo])
      (fun _ hv => abs_totalIntegrand_le S hb hs (Ioo_subset_Icc_self hv) x)).trans
    rw [Real.volume_real_Ioo_of_le hst]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hs) (by positivity)

theorem measurable_totalForcing_at (hg : Measurable g) (v : ℝ) : Measurable (totalForcing S g v) :=
  Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
    ((measurable_refreshProduct M S.moves S.markov_moves (r v) hg).sub hg) measurable_const

private theorem integrand_diff (hg : Measurable g) (hb : ∀ x, |g x| ≤ C)
    (hs : 0 ≤ s) (hsu : s ≤ u) {v : ℝ} (hv : v ∈ Ioo u t) (x : Point d) :
    |totalIntegrand S g s v x - totalIntegrand S g u v x| ≤
      (2*(2*C)*Real.exp (2*t)) * (u-s) := by
  have hC := (abs_nonneg _).trans (hb x)
  have hr : r v ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hs.trans (hsu.trans hv.1.le)))
  unfold totalIntegrand
  rw [← mul_sub, abs_mul, abs_of_pos (show 0 < r v from Real.exp_pos _)]
  apply (mul_le_of_le_one_left (abs_nonneg _) hr).trans
  have hf := measurable_totalForcing_at S hg v
  apply (S.abs_backward_sub_le hf (abs_totalForcing_le S hb v)
    ⟨hs, hsu.trans hv.1.le⟩ ⟨hs.trans hsu, hv.1.le⟩ x).trans
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsu)]
  have h := sub_nonneg.mpr hsu
  have hvt := hv.2.le
  gcongr

private theorem response_shift (hg : Measurable g) (hb : ∀ x, |g x| ≤ C)
    (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (x : Point d) :
    |(∫ v in Ioo s t, totalIntegrand S g s v x) - ∫ v in Ioo u t, totalIntegrand S g u v x| ≤
      (2*C*Real.exp (2*t) + 2*(2*C)*Real.exp (2*t)*t) * (u-s) := by
  have hC := (abs_nonneg _).trans (hb x)
  have hgap := sub_nonneg.mpr hsu
  have hsub : Ioo u t ⊆ Ioo s t := Ioo_subset_Ioo_left hsu
  have hsI := integrableOn_totalIntegrand S hg hb hs t x
  have huI := integrableOn_totalIntegrand S hg hb (hs.trans hsu) t x
  rw [← sub_add_sub_cancel _ (∫ v in Ioo u t, totalIntegrand S g s v x),
    ← setIntegral_sdiff measurableSet_Ioo hsI hsub, ← integral_sub (hsI.mono_set hsub) huI,
    add_mul]
  apply (abs_add_le ..).trans
  apply add_le_add
  · have hsu' : Ioo s t \ Ioo u t ⊆ Ioc s u :=
      fun v hv => ⟨hv.1.1,le_of_not_gt (fun hvu => hv.2 ⟨hvu,hv.1.2⟩)⟩
    apply (norm_setIntegral_le_of_norm_le_const (f := fun v => totalIntegrand S g s v x)
      (s := Ioo s t \ Ioo u t) (μ := volume) (C := 2*C*Real.exp (2*t))
      ((measure_mono hsu').trans_lt (by simp [Real.volume_Ioc]))
      (fun _ hv => abs_totalIntegrand_le S hb hs (Ioo_subset_Icc_self hv.1) x)).trans
    exact mul_le_mul_of_nonneg_left ((measureReal_mono hsu' (by simp [Real.volume_Ioc])).trans_eq
      (Real.volume_real_Ioc_of_le hsu)) (by positivity)
  · apply (norm_setIntegral_le_of_norm_le_const
      (f := fun v => totalIntegrand S g s v x - totalIntegrand S g u v x)
      (s := Ioo u t) (μ := volume) (C := 2*(2*C)*Real.exp (2*t)*(u-s))
      (by simp [Real.volume_Ioo]) (fun _ hv => integrand_diff S hg hb hs hsu hv x)).trans
    rw [Real.volume_real_Ioo_of_le hut, mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_self _ (hs.trans hsu)) (by positivity)) hgap

theorem abs_totalCurve_sub_le (hg : Measurable g) (hb : ∀ x, |g x| ≤ C)
    (hs : s ∈ Icc 0 t) (hu : u ∈ Icc 0 t) (x : Point d) :
    |totalCurve S t g s x - totalCurve S t g u x| ≤
      (C + (2*C*Real.exp (2*t) + 2*(2*C)*Real.exp (2*t)*t)) * |s-u| := by
  wlog hsu : s ≤ u generalizing s u
  · rw [abs_sub_comm, abs_sub_comm s u]
    exact this hu hs (le_of_not_ge hsu)
  have hr : r s ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1)
  have hclock : |r s - r u| ≤ u-s := by
    rw [abs_of_nonneg (sub_nonneg.mpr (show r u ≤ r s from Real.exp_le_exp.mpr
      (neg_le_neg hsu))),show r s - r u = r s * (1-Real.exp (s-u)) by
        rw [mul_sub,mul_one,r,r,← Real.exp_add]; ring_nf]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (sub_nonpos.mpr hsu))) hr).trans (by linarith [Real.add_one_le_exp (s-u)])
  rw [totalCurve_eq S hs.2, totalCurve_eq S hu.2, add_sub_add_comm,
    ← sub_mul, abs_sub_comm s u, abs_of_nonneg (sub_nonneg.mpr hsu), add_mul]
  apply (abs_add_le ..).trans
  apply add_le_add _ (response_shift S hg hb hs.1 hsu hu.2 x)
  rw [abs_mul,mul_comm]
  exact mul_le_mul (hb x) hclock (abs_nonneg _) ((abs_nonneg _).trans (hb x))

/-- The curve is extended constantly even when reports have distinct horizons. -/
theorem totalCurve_regular (ht : t ∈ Icc 0 H) (hg : Measurable g) (hb : ∀ x, |g x| ≤ C) :
    (∀ s ∈ Icc 0 H, Measurable (totalCurve S t g s)) ∧
    (∃ D : ℝ, ∀ s ∈ Icc 0 H, ∀ x, |totalCurve S t g s x| ≤ D) ∧
    UniformTimeTest H (totalCurve S t g) := by
  have hmin (s : ℝ) (hs : s ∈ Icc 0 H) : min s t ∈ Icc 0 t :=
    ⟨le_min hs.1 ht.1, min_le_right ..⟩
  have he (s : ℝ) : totalCurve S t g s = totalCurve S t g (min s t) := by
    funext x
    simp [totalCurve]
  have hC := (abs_nonneg _).trans (hb 0)
  have ht0 := ht.1
  refine ⟨fun s hs => ?_, ⟨C + 2*C*Real.exp (2*t)*t, fun s hs x => ?_⟩, ?_⟩
  · rw [he s]
    exact measurable_totalCurve S hg (hmin s hs).1 (hmin s hs).2
  · rw [he s]
    exact abs_totalCurve_le S hb (hmin s hs).1 (hmin s hs).2 x
  · let K := C + (2*C*Real.exp (2*t) + 2*(2*C)*Real.exp (2*t)*t)
    have hK : 0 ≤ K := by unfold K; positivity
    apply uniformTimeTest_of_lipschitz hK
    intro s hs v hv x
    rw [he s, he v]
    apply (abs_totalCurve_sub_le S hg hb (hmin s hs) (hmin v hv) x).trans
    apply mul_le_mul_of_nonneg_left _ hK
    simpa [Real.dist_eq] using abs_min_sub_min_le_max s t v t

end ParticleReview
