module

public import ParticleReports
public import KernelInvariance

/-! # E2. Rejection paths of the fixed Gaussian walk

The argument of the acceptance test is the proposed destination. Each
rejection uses one of the model's T attempts. All times are log masses. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d : ℕ} (M : Model d)

def rareAcceptance (s : ℝ) (x : Point d) : ℝ :=
  ∫ e, massAcceptance M (r s) x (x + e) ∂M.proposal

def rareHolding (s : ℝ) (x : Point d) : ℝ := (1 - rareAcceptance M s x) ^ M.T

def rareResponse (s b : ℝ) (x : Point d) : ℝ :=
  cutTest M (r b) (fun y => Real.exp (∫ v in Ioo s b, rareHolding M v y)) x

def rareClock (s b : ℝ) : Point d → ℝ :=
  backward M s b (cutTest M (r b) (fun _ => 1))

def rareDecay (x : Point d) (s : ℝ) : ℝ :=
  Real.exp (-2 * ∫ v in Ioi s, 1 - rareHolding M v x)

def rareCoefficient (x : Point d) : ℝ :=
  rareDecay M x 0 + ∫ s in Ioi 0, r s * rareDecay M x s

theorem measurable_rareAcceptance : Measurable (Function.uncurry (rareAcceptance M)) := by
  have hy : Measurable (fun z : (ℝ × Point d) × Point d => z.1.2 + z.2) :=
    (measurable_snd.comp measurable_fst).add measurable_snd
  have hp := M.p_smooth.continuous.measurable
  have hm : Measurable (fun z : (ℝ × Point d) × Point d =>
      massAcceptance M (r z.1.1) z.1.2 (z.1.2 + z.2)) :=
    Measurable.ite (measurableSet_lt (M.measurable_mass.comp hy)
      (Real.measurable_exp.comp (measurable_fst.comp measurable_fst).neg))
      (measurable_const.min ((hp.comp hy).div (hp.comp (measurable_snd.comp measurable_fst))))
      measurable_const
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_rareHolding : Measurable (Function.uncurry (rareHolding M)) :=
  (measurable_const.sub (measurable_rareAcceptance M)).pow_const _

theorem rareAcceptance_mem_Icc (s : ℝ) (x : Point d) : rareAcceptance M s x ∈ Icc 0 1 := by
  have h := fun e => massAcceptance_mem_Icc M (r s) x (x + e)
  refine ⟨integral_nonneg (fun e => (h e).1), ?_⟩
  apply (le_abs_self _).trans
  simpa only [rareAcceptance, Real.norm_eq_abs, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := M.proposal)
      (f := fun e => massAcceptance M (r s) x (x + e)) (C := (1 : ℝ))
      (ae_of_all _ fun e => by rw [Real.norm_eq_abs, abs_of_nonneg (h e).1]; exact (h e).2))

theorem rareHolding_mem_Icc (s : ℝ) (x : Point d) : rareHolding M s x ∈ Icc 0 1 := by
  obtain ⟨hl,hu⟩ := rareAcceptance_mem_Icc M s x
  exact ⟨pow_nonneg (sub_nonneg.mpr hu) _, pow_le_one₀ (sub_nonneg.mpr hu) (sub_le_self _ hl)⟩

end ParticleReview
