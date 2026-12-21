module

public import ParticleScaleNormal
import Mathlib.MeasureTheory.Group.Integral

/-! # Adaptation B. A uniform minorization at each fixed isotropic scale

The Gaussian density floor on the diameter ball contributes an inverse
mass factor. The Metropolis ratio supplies the prior density at each
admitted destination, divided by a common local upper bound. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter NestedSampling
open scoped Topology
namespace ParticleReview
variable {d : ℕ} (M : Model d)

private theorem scale_density_upper :
    ∃ P : ℝ, 0 < P ∧ ∀ᶠ s : ℝ in atTop, ∀ x, M.mass x < r s → M.p x ≤ P := by
  obtain ⟨m,hm⟩ := M.minimum_zero
  obtain ⟨_,A,_,hA,hb⟩ := scaleBalls M hm
  obtain ⟨y,_,hy⟩ := (isCompact_closedBall m 1).exists_isMaxOn
    (nonempty_closedBall.mpr zero_le_one) M.p_smooth.continuous.continuousOn
  have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) M.dim
  have ht : Tendsto (fun s : ℝ => Real.exp (-s / (d:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const (Nat.cast_pos.mpr hd))
  refine ⟨M.p y,M.p_pos y,?_⟩
  filter_upwards [hb,(ht.const_mul A).eventually
    (gt_mem_nhds (by simp : A * 0 < 1))] with s hs hR
  exact fun _ hx => hy (closedBall_subset_closedBall hR.le (hs.2 hx))

private theorem translated_prior (x : Point d) (f : Point d → ℝ) :
    (∫ z, M.p (x+z) * f (x+z)) = ∫ y, f y ∂M.prior := by
  rw [integral_add_left_eq_self (fun y => M.p y * f y)]
  change _ = ∫ y, f y ∂volume.withDensity (fun y => ENNReal.ofReal (M.p y))
  rw [integral_withDensity_eq_integral_toReal_smul M.p_smooth.continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (M.p_pos _).le,smul_eq_mul]

private theorem scale_payoff_lower {P s : ℝ} (hP : 0 < P)
    (hp : ∀ y, M.mass y < r s → M.p y ≤ P)
    {f : Point d → ℝ} (hf : ∀ y, 0 ≤ f y) {x : Point d} (hx : M.mass x < r s) (z : Point d) :
    P⁻¹ * (M.p (x+z) * cutTest M (r s) f (x+z)) ≤ attemptPayoff M (r s) f (x,z) := by
  obtain ⟨ha,hb⟩ := massAcceptance_mem_Icc M (r s) x (x+z)
  apply le_add_of_le_of_nonneg _ (mul_nonneg (sub_nonneg.mpr hb) (hf x))
  by_cases hy : M.mass (x+z) < r s
  · rw [cutTest,ite_eq_left hy,← mul_assoc,← div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_right _ (hf _)
    rw [massAcceptance,ite_eq_left hy]
    exact le_min ((div_le_one hP).mpr (hp _ hy))
      (div_le_div_of_nonneg_left (M.p_pos _).le (M.p_pos _) (hp _ hx))
  · rw [cutTest,ite_eq_right hy,mul_zero,mul_zero]
    exact mul_nonneg ha (hf _)

/-- One strictly censored prior Metropolis step dominates a fixed
fraction of the conditional prior at every late level and every live seed. -/
theorem scaleMinorizes {σ : ℝ} (hσ : 0 < σ) :
    ∃ ε ∈ Ioo (0:ℝ) 1, ∀ᶠ s : ℝ in atTop, ScaleMinorizes M s (scaleKernel M σ s) ε := by
  obtain ⟨D,hD,hd⟩ := scaleDiameter M
  obtain ⟨P,hP,hp⟩ := scale_density_upper M
  obtain ⟨c,hc,h⟩ := scaleNormal_lower (lt_of_lt_of_le (by decide : 0 < 2) M.dim) hσ hD
  refine ⟨min (c / P) (1/2),⟨lt_min (div_pos hc hP) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩,?_⟩
  filter_upwards [hd,hp] with s hs hu
  intro f hf hn x hx
  obtain ⟨B,hB⟩ := hf.bound
  rw [scaleKernel,refreshStep_randomWalkKernel M _ _ f hf.meas hB]
  let g := fun z => P⁻¹ * (M.p (x+z) * cutTest M (r s) f (x+z))
  have hi : Integrable (fun z => attemptPayoff M (r s) f (x,z)) (scaleNormal d σ s) :=
    .of_bound ((measurable_attemptPayoff M (r s) hf.meas).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
        (ae_of_all _ fun z => abs_attemptPayoff_le M (r s) hB (x,z))
  have hcut (y) : 0 ≤ cutTest M (r s) f y := by
    unfold cutTest
    split
    · exact hn _
    · exact le_rfl
  have hg (z) : 0 ≤ g z := mul_nonneg (inv_nonneg.mpr hP.le)
    (mul_nonneg (M.p_pos _).le (hcut _))
  have hz (z) (hbig : D * Real.exp (-s / (d:ℝ)) < ‖z‖) : g z = 0 := by
    have ho : ¬ M.mass (x+z) < r s := fun hy =>
      hbig.not_ge (by simpa using hs (x+z) x hy hx)
    simp [g,cutTest,ho]
  have hr : 0 < r s := Real.exp_pos _
  calc
    _ ≤ c / P * fluidLiveMean M s f :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (div_nonneg (integral_nonneg hcut) hr.le)
    _ = c / r s * ∫ z, g z := by
      unfold g fluidLiveMean
      rw [integral_const_mul,translated_prior M x (cutTest M (r s) f)]
      ring
    _ ≤ _ := h s _ _ hi hg (scale_payoff_lower M hP hu hn hx) hz

end ParticleReview
