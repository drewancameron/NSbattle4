module

public import ParticleBandHighInput
public import ParticleLateAreaMoment
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! # Integrating the strict rank errors in twelfth moment

Apply Jensen on the finite rank interval before taking the expectation
over runs. This keeps the length of the interval as a full factor. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking.High
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {n : ℕ} {A η : ℝ}

private theorem jensen {ν : Measure ℝ} [IsFiniteMeasure ν] {g : ℝ → ℝ}
    (hg : Measurable g) (hb : ∀ x, g x ∈ Icc (0:ℝ) 1) :
    ‖∫ x, g x ∂ν‖ ^ 12 ≤ ν.real univ ^ 11 * ∫ x, ‖g x‖ ^ 12 ∂ν := by
  by_cases h : ν = 0
  · simp [h]
  let : NeZero ν := ⟨h⟩
  have hc : 0 < ν.real univ := measureReal_univ_pos
  have hi : Integrable g ν := .of_bound hg.aestronglyMeasurable 1
    (ae_of_all _ fun x => (Real.norm_of_nonneg (hb x).1).le.trans (hb x).2)
  have hp : Integrable (fun x => g x ^ 12) ν := .of_bound (hg.pow_const _).aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (pow_nonneg (hb x).1 _)]
      exact pow_le_one₀ (hb x).1 (hb x).2)
  have hj := (convexOn_pow (𝕜 := ℝ) 12).map_average_le (by fun_prop) isClosed_Ici
    (ae_of_all _ (fun x => (hb x).1)) hi hp
  simp only [average_eq,smul_eq_mul,mul_pow,inv_pow] at hj
  simp_rw [Real.norm_of_nonneg (integral_nonneg fun x => (hb x).1),
    Real.norm_of_nonneg (hb _).1]
  refine ((inv_mul_le_iff₀ (pow_pos hc 12)).mp hj).trans_eq ?_
  rw [← mul_assoc,show ν.real univ ^ 12 = ν.real univ ^ 11 * ν.real univ from pow_succ _ _,
    mul_inv_cancel_right₀ hc.ne']

private theorem averaged {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ν : Measure ℝ) [IsFiniteMeasure ν] (F : ℝ → Ω → ℝ)
    (hm : Measurable (Function.uncurry F)) (hfb : ∀ a ω, F a ω ∈ Icc (0:ℝ) 1)
    (hν : ν.real univ = η) (hη : 0 ≤ η) {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ᵐ a ∂ν, lpNorm (F a) 12 μ ≤ c) :
    Cap μ (fun ω => ∫ a, F a ω ∂ν) (η * c) := by
  have hb (a ω) : |F a ω| ≤ 1 :=
    (abs_of_nonneg (hfb a ω).1).trans_le (hfb a ω).2
  let Y := fun ω => ∫ a, F a ω ∂ν
  have hy : MemLp Y 12 μ := by
    apply MemLp.of_bound (hm.stronglyMeasurable.integral_prod_left (μ := ν)).aestronglyMeasurable
      (1 * ν.real univ)
    exact ae_of_all _ fun ω => norm_integral_le_of_norm_le_const (ae_of_all _ fun a => hb a ω)
  have he := hη
  refine ⟨Y,hy,(pow_le_pow_iff_left₀ lpNorm_nonneg (mul_nonneg he hc)
    (by decide : (12:ℕ) ≠ 0)).mp ?_,fun _ => le_rfl⟩
  rw [twelfth hy.aestronglyMeasurable]
  have hp : Integrable (Function.uncurry fun a ω => ‖F a ω‖ ^ 12) (ν.prod μ) := by
    refine .of_bound (hm.norm.pow_const 12).aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
    change ‖‖F z.1 z.2‖ ^ 12‖ ≤ 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (norm_nonneg _) (hb _ _)
  have hl : ∀ᵐ a ∂ν, (∫ ω, ‖F a ω‖ ^ 12 ∂μ) ≤ c ^ 12 := by
    filter_upwards [hF] with a ha
    have hf : Measurable (F a) := hm.comp ((measurable_const (a := a)).prodMk measurable_id)
    rw [← twelfth hf.aestronglyMeasurable]
    exact pow_le_pow_left₀ lpNorm_nonneg ha _
  calc
    _ ≤ ∫ ω, ν.real univ ^ 11 * (∫ a, ‖F a ω‖ ^ 12 ∂ν) ∂μ := by
      apply integral_mono (MemLp.integrable_norm_pow (p := 12) (by simpa using hy) (by decide))
        (hp.integral_prod_right.const_mul _)
      exact fun ω => jensen (g := fun a => F a ω) (hm.comp (measurable_id.prodMk (measurable_const (a := ω))))
        (fun a => hfb a ω)
    _ = η ^ 11 * (∫ a, ∫ ω, ‖F a ω‖ ^ 12 ∂μ ∂ν) := by
      rw [integral_const_mul,integral_integral_swap hp,hν]
    _ ≤ η ^ 11 * (∫ _ : ℝ, c ^ 12 ∂ν) := mul_le_mul_of_nonneg_left
      (integral_mono_ae hp.integral_prod_left (integrable_const _) hl) (by positivity)
    _ = _ := by rw [integral_const,hν,smul_eq_mul]; ring

theorem TotalControl.area (h : TotalControl S n A)
    (hη : η ∈ Icc (0:ℝ) 1) (j k : ℕ) :
    Cap (runLaw M.toSamplerData n)
      (fun ω => ∫ a in Ioc 0 η, mismatch S n j k a ω) (η * (A + 2/population n)) := by
  let μ := runLaw M.toSamplerData n
  let ν := volume.restrict (Ioc 0 η)
  let F := mismatch S n j k
  have hm := mismatch_measurable S n j k
  have hν : ν.real univ = η := by simp [ν,Measure.real, Real.volume_Ioc,hη.1]
  have hN : 0 < population n := by unfold population; positivity
  let c := A + 2 / population n
  have hc : 0 ≤ c := add_nonneg (lpNorm_nonneg.trans (h.rank hη k).choose_spec.2.1)
    (by positivity)
  refine averaged μ ν F hm (mismatch_bounds S n j k) hν hη.1 hc ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := η))]
    with a hat
  apply ((h.rank ⟨hat.1.le,hat.2.trans hη.2⟩ k).add
    (Cap.const μ (by positivity : 0 ≤ 2 / population n))).lp
  intro ω
  rw [abs_of_nonneg (mismatch_bounds S n j k a ω).1]
  exact mismatch_le S n j k a ω

end ParticleReview.Shrinking.High
