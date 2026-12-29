module

public import ParticleMirrorRank
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The two ranks of a reflection orbit

When exactly one rank passes the terminal test, the worse rank y has
response (exp (b-s) - exp (b+s) y²)/2 until the moving cut excludes
it. Its partner gets the rest. The formula also deals with orbits
on which both ranks pass or both fail. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview

def mirrorLoss (b s y : ℝ) :=
  if y < r s then (exp (b-s) - exp (b+s) * y^2) / 2 else 0

def mirrorOrbit (b s z : ℝ) : ℝ :=
  if z < r b then
    if mirrorRank z < r b then exp (b-s) else exp (b-s) - mirrorLoss b s (mirrorRank z)
  else if mirrorRank z < r b then mirrorLoss b s z else 0

def mirrorStep (b s z : ℝ) : ℝ :=
  if z < r s then
    if mirrorRank z < r s then mirrorOrbit b s (mirrorRank z) else mirrorOrbit b s z
  else 0

variable {s b y z : ℝ}

theorem measurable_mirrorOrbit (b : ℝ) :
    Measurable (Function.uncurry (mirrorOrbit b)) := by
  unfold Function.uncurry mirrorOrbit mirrorLoss r
  have : Measurable (fun p : ℝ × ℝ => mirrorRank p.2) := measurable_mirrorRank.comp measurable_snd
  have hr : Measurable (fun p : ℝ × ℝ => exp (-p.1)) := measurable_exp.comp measurable_fst.neg
  have he : Measurable (fun p : ℝ × ℝ => exp (b-p.1)) :=
    measurable_exp.comp (measurable_const.sub measurable_fst)
  have hp : Measurable (fun p : ℝ × ℝ => exp (b+p.1)) :=
    measurable_exp.comp (measurable_const.add measurable_fst)
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_const)
    (Measurable.ite (measurableSet_lt this measurable_const) he (he.sub
      (Measurable.ite (measurableSet_lt this hr)
        ((he.sub (hp.mul (this.pow_const 2))).div_const 2) measurable_const)))
    (Measurable.ite (measurableSet_lt this measurable_const)
      (Measurable.ite (measurableSet_lt measurable_snd hr)
        ((he.sub (hp.mul (measurable_snd.pow_const 2))).div_const 2) measurable_const)
      measurable_const)

theorem mirrorLoss_bounds (b s : ℝ) (hy : 0 ≤ y) :
    mirrorLoss b s y ∈ Icc 0 (exp (b-s)) := by
  unfold mirrorLoss
  split_ifs with h
  · have he : exp (b+s) * r s ^ 2 = exp (b-s) := by
      rw [r,sq,← exp_add,← exp_add]
      ring_nf
    have hle : exp (b+s) * y^2 ≤ exp (b-s) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h.le 2) (exp_pos _).le).trans_eq he
    constructor <;> nlinarith [exp_pos (b-s), mul_nonneg (exp_pos (b+s)).le (sq_nonneg y)]
  · exact ⟨le_rfl,(exp_pos _).le⟩

theorem mirrorOrbit_bounds (b s : ℝ) (hz : z ∈ Ico (0:ℝ) 1) :
    mirrorOrbit b s z ∈ Icc 0 (exp (b-s)) := by
  have h := mirrorLoss_bounds b s (mirrorRank_mem hz).1
  rw [mem_Icc] at h
  unfold mirrorOrbit
  split_ifs
  · exact ⟨(exp_pos _).le,le_rfl⟩
  · exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  · exact mirrorLoss_bounds b s hz.1
  · exact ⟨le_rfl,(exp_pos _).le⟩

theorem mirrorOrbit_abs (b s : ℝ) (z : ℝ) (hz : z ∈ Ico (0:ℝ) 1) :
    |mirrorOrbit b s z| ≤ exp (b-s) := by
  obtain ⟨hn,hu⟩ := mirrorOrbit_bounds b s hz
  rwa [abs_of_nonneg hn]

private theorem orbit_exp (h : s ≤ b) :
    (∫ u in Ioo s b, exp (b-u)) = exp (b-s) - 1 := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_comp_sub_left exp,integral_exp,sub_self,exp_zero]

def mirrorFlow (b s y : ℝ) : ℝ :=
  if y < r s then exp (b-s) - mirrorLoss b s y else 0

private theorem mirrorLoss_integral (hy : r b ≤ y) (s : ℝ) :
    (∫ u in Ioo s b, mirrorFlow b u y) = mirrorLoss b s y := by
  have hy0 : 0 < y := (exp_pos _).trans_le hy
  let t := -log y
  have ht : t ≤ b := neg_le.mp ((le_log_iff_exp_le hy0).mpr hy)
  have hr (u : ℝ) : y < r u ↔ u < t := by
    rw [r,← log_lt_iff_lt_exp hy0]
    unfold t
    constructor <;> intro h <;> linarith
  let F := fun u => (exp (b-u) + exp (b+u) * y^2) / 2
  have he : (∫ u in Ioo s b, mirrorFlow b u y) = ∫ u in Ioo s t, F u := by
    have hh : Ioo s b ∩ Iio t = Ioo s t := by
      ext u
      simp only [mem_inter_iff,mem_Ioo,mem_Iio]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_le ht⟩,h.2⟩⟩
    rw [← hh,← setIntegral_indicator measurableSet_Iio]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u _
    by_cases h : u < t
    · rw [indicator_of_mem (show u ∈ Iio t from h)]
      simp only [mirrorFlow,mirrorLoss,ite_eq_left ((hr u).mpr h),F]
      ring
    · simp [mirrorFlow,hr,h]
  simp only [he,mirrorLoss,hr]
  split_ifs with h
  · have h₁ : IntervalIntegrable (fun u => exp (b-u)) volume s t := by
      exact (by fun_prop : Continuous (fun u => exp (b-u))).intervalIntegrable ..
    have h₂ : IntervalIntegrable (fun u => exp (b+u) * y^2) volume s t := by
      exact (by fun_prop : Continuous (fun u => exp (b+u) * y^2)).intervalIntegrable ..
    have hc : exp (b+t) * y^2 = exp (b-t) := by
      change exp (b + -log y) * y^2 = exp (b - -log y)
      rw [show y^2 = exp (log y) * exp (log y) by rw [exp_log hy0,sq],← exp_add,← exp_add]
      ring_nf
    unfold F
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le h.le,
      intervalIntegral.integral_div,intervalIntegral.integral_add h₁ h₂,
      intervalIntegral.integral_mul_const,intervalIntegral.integral_comp_add_left exp,
      intervalIntegral.integral_comp_sub_left exp,integral_exp,integral_exp]
    linarith
  · simp [Ioo_eq_empty_of_le (le_of_not_gt h)]

private theorem mirrorFlow_integrable (b s y : ℝ) :
    IntegrableOn (fun u => mirrorFlow b u y) (Ioo s b) := by
  have he : (fun u => mirrorFlow b u y) =
      {u | y < r u}.indicator (fun u => (exp (b-u) + exp (b+u) * y^2) / 2) := by
    funext u
    simp only [indicator,mem_ofPred_eq,mirrorFlow,mirrorLoss]
    split_ifs <;> ring
  rw [he]
  exact ((show Continuous (fun u => (exp (b-u) + exp (b+u) * y^2) / 2) by
    fun_prop).integrableOn_Icc.mono_set Ioo_subset_Icc_self).indicator
      (measurableSet_lt measurable_const (by unfold r; fun_prop))

theorem mirrorOrbit_first (hs : s ≤ b) (hz : z ∈ Ico (0:ℝ) 1) :
    mirrorOrbit b s z =
      (if z < r b then 1 else 0) + ∫ u in Ioo s b, mirrorStep b u z := by
  have hR := mirrorRank_mirrorRank hz
  have hE := orbit_exp hs
  have hr (u : ℝ) (hu : u ∈ Ioo s b) : r b ≤ r u :=
    exp_le_exp.mpr (neg_le_neg hu.2.le)
  unfold mirrorOrbit
  split_ifs with h hy hy
  · have he : (∫ u in Ioo s b, mirrorStep b u z) = ∫ u in Ioo s b, exp (b-u) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      simp [mirrorStep,mirrorOrbit,h,hy,hR,h.trans_le (hr u hu),hy.trans_le (hr u hu)]
    rw [he,hE]
    ring
  · have he : (∫ u in Ioo s b, mirrorStep b u z) =
        ∫ u in Ioo s b, exp (b-u) - mirrorFlow b u (mirrorRank z) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      by_cases hv : mirrorRank z < r u
      · simp [mirrorStep,mirrorOrbit,mirrorFlow,h,hy,hR,h.trans_le (hr u hu),hv]
      · simp [mirrorStep,mirrorOrbit,mirrorFlow,mirrorLoss,h,hy,h.trans_le (hr u hu),hv]
    rw [he,integral_sub ((show Continuous (fun u => exp (b-u)) by
      fun_prop).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (mirrorFlow_integrable b s _),mirrorLoss_integral (le_of_not_gt hy),hE]
    ring
  · rw [zero_add,← mirrorLoss_integral (le_of_not_gt h)]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    simp [mirrorStep,mirrorOrbit,mirrorFlow,h,hy,hR,hy.trans_le (hr u hu)]
  · rw [zero_add]
    symm
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro u _
    simp [mirrorStep,mirrorOrbit,h,hy,hR]

end ParticleReview
