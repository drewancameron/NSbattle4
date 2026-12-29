module

public import ParticleMeshFlow
public import ParticleMeshOdds

/-! # Limit of the centre of the count transform

On the prefix the interval primitive agrees with the integral over the
open interval. This identifies both the initial and immigration losses
with the same finite-prefix odds. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology NestedSampling Set
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (x : Point d) {t : ℝ}

theorem meshLog_loss (J : ℕ) (ht : 0 ≤ t) {s : ℝ} (hs : s ≤ J) :
    1 - exp (-meshLog M x J t s) = meshOddsLoss M x t J s := by
  have h : 0 < 1 + meshOdds M x t J s :=
    add_pos_of_pos_of_nonneg one_pos (meshOdds_nonneg M x ht _ _)
  have he : meshLog M x J t s = log (1 + meshOdds M x t J s) := by
    rw [meshLog,intervalIntegral.integral_of_le hs,integral_Ioc_eq_integral_Ioo,meshOdds]
  rw [he,exp_neg,exp_log h,meshOddsLoss]
  field_simp
  ring

theorem meshFlow_exponent (a : ℝ) (J : ℕ) (ht : 0 ≤ t) :
    -meshImm M x a J t 0 - a * (1 - exp (-meshLog M x J t 0)) =
      -a * meshOddsExponent M x t J := by
  have hJ : 0 ≤ (J:ℝ) := Nat.cast_nonneg _
  have hi : meshImm M x a J t 0 =
      a * ∫ s in Ioo (0:ℝ) J, exp s * (1 - rareHolding M s x) * meshOddsLoss M x t J s := by
    rw [meshImm,intervalIntegral.integral_of_le hJ,integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    dsimp only
    rw [meshLog_loss M x J ht hs.2.le]
    ring
  rw [hi,meshLog_loss M x J ht hJ,meshOddsExponent]
  ring

theorem meshFlow_limit (a : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun J : ℕ => (Real.exp (-meshImm M x a J t 0 -
      a * (1 - Real.exp (-meshLog M x J t 0))) : ℂ))
      atTop (𝓝 (Real.exp (-a * meshExponent M x t) : ℂ)) := by
  simp_rw [meshFlow_exponent M x a _ ht]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp
    (Real.continuous_exp.continuousAt.tendsto.comp
      ((meshOddsExponent_tendsto_nat M x ht).const_mul (-a)))

end ParticleReview.Shrinking
