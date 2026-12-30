module

public import ParticleWeightedBound
public import ParticleWeightedClass
public import ParticleWeightedTrim
public import ParticleWeightedPowerSigns

/-! # Bounded approximations on the actual rows

The correction and discarded part both vanish outside the low-rank region. Its
prior integral restores the mean for every auxiliary factor at once.
The approximation sequence is fixed before the selector is chosen. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling Filter Topology
namespace ParticleReview.Intrinsic
open Menu

variable {Y : Type*} [MeasurableSpace Y] [MeasurableEq (ℝ × Y)]
    {ν : Measure Y} [IsProbabilityMeasure ν] {m : ℕ} {hm : 0 < m}
    (D : Run ν down hm) {H γ : ℝ} {g : Y → ℝ}

/-- Square integrability of the radial factor suffices provided it is
bounded outside the low-rank region for the chosen horizon. -/
theorem root_product (hH : 0 ≤ H) {f : ℝ → ℝ} (hf : Measurable f)
    (h2 : Integrable (fun t => f t ^ 2) radial)
    (hb : ∃ B : ℝ, ∀ t, r H / 4 ≤ tailRank t → |f t| ≤ B)
    (hg : Measurable g) (bg : ∀ y, |g y| ≤ 1) :
    RootApprox D H (fun x => f x.1 * g x.2) := by
  have hi := ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr h2).integrable
    (by norm_num)
  obtain ⟨v,hv,hl,hp⟩ := radial_trim hf hi h2 (div_pos (Real.exp_pos _) (by norm_num : (0:ℝ) < 4)) hb
  have hmv (k) := (hv k).1
  have hiv (k) : Integrable (v k) radial := by
    obtain ⟨B,b⟩ := (hv k).2.1
    exact .of_bound (hmv k).aestronglyMeasurable B (ae_of_all _ b)
  have he (k) : (∫ t, v k t ∂radial) = ∫ t, f t ∂radial := by
    have hz := (hv k).2.2.2.1
    rw [integral_sub hi (hiv k)] at hz
    exact (sub_eq_zero.mp hz).symm
  refine ⟨(hf.comp measurable_fst).mul (hg.comp measurable_snd),
    product_integrable ν hi hg bg, fun k x => v k x.1 * g x.2,
    fun k => ((hmv k).comp measurable_fst).mul (hg.comp measurable_snd), ?_, ?_, ?_⟩
  · intro k
    obtain ⟨B,b⟩ := (hv k).2.1
    refine ⟨B,fun x => ?_⟩
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (bg _)).trans (b _)
  · intro k
    rw [prior,integral_prod_mul (v k) g,integral_prod_mul f g,he]
  · intro C ε hε η hη
    have h := tail_small D C hH (f := fun k t => f t - v k t)
      (fun k => hf.sub (hmv k)) (fun k => hi.sub (hiv k))
      (fun k => (hv k).2.2.2.1) (fun k => (hv k).2.2.1)
      (fun k => (hv k).2.2.2.2) hl hp hg bg hε hη
    have heq (k) : (fun x : ℝ × Y => f x.1 * g x.2) - (fun x => v k x.1 * g x.2) =
        fun x => (f x.1 - v k x.1) * g x.2 := funext fun _ => (sub_mul ..).symm
    simpa only [heq] using h

theorem root_weighted_power (hH : 0 ≤ H) (hγ : γ ∈ Ioo (0:ℝ) (1/2))
    (hg : Measurable g) (bg : ∀ y, |g y| ≤ 1) :
    RootApprox D H (fun x => up x * (power γ x * g x.2)) := by
  simp_rw [← mul_assoc]
  have hf : Measurable (fun t : ℝ => (1 - tailRank t) * (max 0 t) ^ γ) :=
    (measurable_const.sub measurable_tailRank).mul
      ((measurable_const.max measurable_id).pow_const γ)
  exact root_product D hH hf (weighted_power_radial hγ).2
    (weighted_power_local hγ.1 (div_pos (Real.exp_pos _) (by norm_num))) hg bg

end ParticleReview.Intrinsic
