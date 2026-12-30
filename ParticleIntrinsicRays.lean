module

public import ParticleIntrinsicRank
public import ParticleIntrinsicRefresh

/-! # A singular prior on two parallel rays

A fair sign selects a ray independently of the radial coordinate. Both
scores depend only on that coordinate, so weighting preserves the fair
sign. Every finite sequence of strict attempts stays on the rays. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace ParticleReview.Intrinsic

def coin : Measure ℝ :=
  (1 / 2 : ENNReal) • Measure.dirac (-1 : ℝ) + (1 / 2 : ENNReal) • Measure.dirac (1 : ℝ)

instance : IsProbabilityMeasure coin := by
  constructor
  simpa [coin] using ENNReal.add_halves 1

theorem coin_minus : coin.real {(-1 : ℝ)} = 1 / 2 := by
  norm_num [coin,measureReal_def,ENNReal.toReal_div]

theorem coin_plus : coin.real {(1 : ℝ)} = 1 / 2 := by
  norm_num [coin,measureReal_def,ENNReal.toReal_div]

def rays : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ (p.2 = -1 ∨ p.2 = 1)}

private theorem rays_eq : rays = Ici (0 : ℝ) ×ˢ ({-1, 1} : Set ℝ) := rfl

theorem measurableSet_rays : MeasurableSet rays := by
  rw [rays_eq]
  exact measurableSet_Ici.prod (Set.toFinite _).measurableSet

theorem rays_null : volume rays = 0 := by
  rw [rays_eq,Measure.volume_eq_prod,Measure.prod_prod,
    (Set.toFinite ({-1, 1} : Set ℝ)).measure_zero,mul_zero]

theorem radial_nonneg : radial (Ici 0) = 1 := by
  rw [radial,Measure.map_apply measurable_subtype_coe measurableSet_Ici,
    show Subtype.val ⁻¹' Ici (0:ℝ) = (univ : Set (Ici (0:ℝ))) from
      eq_univ_of_forall fun x => x.2,measure_univ]

theorem prior_rays : prior coin rays = 1 := by
  rw [rays_eq,prior,Measure.prod_prod,radial_nonneg,one_mul]
  simpa [coin] using ENNReal.add_halves 1

theorem prior_singular : prior coin ⟂ₘ volume :=
  ⟨raysᶜ,measurableSet_rays.compl,(prob_compl_eq_zero_iff measurableSet_rays).mpr prior_rays,
    by rw [compl_compl,rays_null]⟩

private theorem attempt_rays {z : ℝ → ℝ} (hz : Measurable z) (a : ℝ) (p : Mix.Weight)
    {x : ℝ × ℝ} (hx : x ∈ rays) : accepted radial coin z a p x rays = 1 := by
  have := accepted_markov radial coin hz a p
  have hm : Measurable (fun y : ℝ × ℝ => if z y.1 < a then y else x) :=
    Measurable.ite (measurableSet_lt (hz.comp measurable_fst) measurable_const)
      measurable_id measurable_const
  have hs : rays ⊆ (fun y : ℝ × ℝ => if z y.1 < a then y else x) ⁻¹' rays := by
    intro y hy
    simp only [mem_preimage]
    split <;> assumption
  have hf : Menu.redrawFst radial x rays = 1 := by
    rw [Menu.redrawFst_apply radial x measurableSet_rays]
    have he : (fun w => (w,x.2)) ⁻¹' rays = Ici (0:ℝ) := by
      ext w
      simp [rays,show x.2 = -1 ∨ x.2 = 1 from hx.2]
    rw [he,radial_nonneg]
  apply le_antisymm prob_le_one
  rw [accepted_apply radial coin hz,Measure.map_apply hm measurableSet_rays]
  refine le_trans ?_ (measure_mono hs)
  rw [Mix.kernel_apply,Measure.add_apply,Measure.smul_apply,Measure.smul_apply]
  simp only [branches,Bool.cond_true,Bool.cond_false,Kernel.const_apply,
    show radial.prod coin rays = 1 from prior_rays,hf,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_add p.2.1 (sub_nonneg.mpr p.2.2),add_sub_cancel,ENNReal.ofReal_one]

/-- All finite powers preserve the support from every seed on either ray. -/
theorem accepted_rays {z : ℝ → ℝ} (hz : Measurable z) (a : ℝ) (p : Mix.Weight)
    (k : ℕ) {x : ℝ × ℝ} (hx : x ∈ rays) :
    (accepted radial coin z a p ^ k) x rays = 1 := by
  induction k with
  | zero =>
    rw [pow_zero]
    change Measure.dirac x rays = _
    rw [Measure.dirac_apply' _ measurableSet_rays,indicator_of_mem hx]
    rfl
  | succ k ih =>
    have := accepted_pow_markov radial coin hz a p k
    have hae := (mem_ae_iff_prob_eq_one measurableSet_rays).mpr ih
    rw [Kernel.pow_succ_apply_eq_lintegral _ _ _ measurableSet_rays]
    refine (lintegral_congr_ae (g := fun _ => (1:ENNReal)) ?_).trans (by simp)
    filter_upwards [hae] with y hy
    exact attempt_rays hz a p hy

/-- Indicator of the ray with positive sign. -/
def bright (x : ℝ × ℝ) : ℝ := if x.2 = 1 then 1 else 0

theorem bright_measurable : Measurable bright :=
  Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    measurable_const measurable_const

theorem bright_bound (x : ℝ × ℝ) : |bright x| ≤ 1 := by
  unfold bright
  split <;> norm_num

private theorem coin_indicator :
    (∫ y, (if y = 1 then (1:ℝ) else 0) ∂coin) = 1/2 := by
  simpa [indicator,coin_plus] using
    integral_indicator_const (μ := coin) (1:ℝ) (measurableSet_singleton (1:ℝ))

theorem bright_mean : (∫ x, bright x ∂prior coin) = 1/2 := by
  unfold bright
  rw [prior,integral_fun_snd (fun y : ℝ => if y = 1 then (1:ℝ) else 0),
    probReal_univ,one_smul,coin_indicator]

/-- Any score depending only on the radius gives posterior mass one half
to the bright ray whenever the normalising integral is nonzero. -/
theorem bright_posterior (f : ℝ → ℝ) (h : (∫ x, f x.1 ∂prior coin) ≠ 0) :
    (∫ x, f x.1 * bright x ∂prior coin) / (∫ x, f x.1 ∂prior coin) = 1/2 := by
  apply (div_eq_iff h).mpr
  rw [prior]
  unfold bright
  rw [integral_prod_mul f (fun y : ℝ => if y = 1 then (1:ℝ) else 0),coin_indicator,
    integral_fun_fst f,probReal_univ,one_smul,mul_comm]

theorem bright_down :
    (∫ x, down x * bright x ∂prior coin) / (∫ x, down x ∂prior coin) = 1/2 :=
  bright_posterior (fun t => 1 / (1 + max 0 t))
    (show (∫ x, down x ∂prior coin) ≠ 0 by rw [down_mean]; norm_num)

theorem bright_up :
    (∫ x, up x * bright x ∂prior coin) / (∫ x, up x ∂prior coin) = 1/2 :=
  bright_posterior (fun t => 1 - 1 / (1 + max 0 t))
    (show (∫ x, up x ∂prior coin) ≠ 0 by rw [up_mean]; norm_num)

end ParticleReview.Intrinsic
