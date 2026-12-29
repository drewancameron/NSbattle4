module

public import ParticleMeshFlow
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # Fixed-prefix centre of the interval count transform -/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (x : Point d) (l a : ℝ) (J : ℕ) (t : ℝ)

def meshFactor (n : ℕ) (y : Point d) : ℂ :=
  Real.exp (-(meshLog M x J t 0) * meshCell M l a n y)

def meshCoeff (_n : ℕ) : ℂ := Real.exp (-meshImm M x a J t 0)

theorem meshFactor_measurable (n : ℕ) : Measurable (meshFactor M x l a J t n) :=
  Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp
    ((meshCell_measurable M l a n).const_mul _))

private theorem cell_nonneg (n : ℕ) (y : Point d) : 0 ≤ meshCell M l a n y := by
  unfold meshCell; split <;> simp

theorem meshFactor_contract (hl : 0 ≤ meshLog M x J t 0) (n : ℕ) (y : Point d) :
    ‖meshFactor M x l a J t n y‖ ≤ 1 := by
  rw [meshFactor,Complex.norm_of_nonneg (exp_nonneg _)]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl)
    (cell_nonneg ..))

theorem meshCoeff_le (hi : 0 ≤ meshImm M x a J t 0) (n : ℕ) :
    ‖meshCoeff M x a J t n‖ ≤ 1 := by
  rw [meshCoeff,Complex.norm_of_nonneg (exp_nonneg _)]
  exact exp_le_one_iff.mpr (neg_nonpos.mpr hi)

private theorem meshFactor_eq (n : ℕ) (y : Point d) :
    meshFactor M x l a J t n y =
      ↑(1 - (1 - exp (-meshLog M x J t 0)) * meshCell M l a n y : ℝ) := by
  unfold meshFactor meshCell
  split <;> simp

theorem meshFactor_rare (h₀ : 0 ≤ l) (ha : l ≤ a) (hl : 0 ≤ meshLog M x J t 0) :
    ∃ A : ℝ, ∀ᶠ n in atTop, population n *
      (∫ y, ‖meshFactor M x l a J t n y - 1‖ ∂M.prior) ≤ A := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine ⟨a-l,?_⟩
  filter_upwards [hN.eventually (eventually_ge_atTop a)] with n hn
  have hp : 0 < population n := by unfold population; positivity
  have hz := meshCell_prior M h₀ ha n hn
  have hi : Integrable (meshFactor M x l a J t n) M.prior :=
    .of_bound (meshFactor_measurable M x l a J t n).aestronglyMeasurable 1
      (ae_of_all _ (meshFactor_contract M x l a J t hl n))
  have hj : Integrable (meshCell M l a n) M.prior :=
    .of_bound (meshCell_measurable M l a n).aestronglyMeasurable 1 (ae_of_all _ (meshCell_bound M l a n))
  refine (mul_le_mul_of_nonneg_left (integral_mono
    (hi.sub (integrable_const (1:ℂ))).norm hj ?_) hp.le).trans_eq ?_
  rotate_left
  · rw [hz,mul_div_cancel₀ _ hp.ne']
  intro y
  let z := meshCell M l a n y
  let r := 1 - exp (-meshLog M x J t 0)
  have hr : 0 ≤ r := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hl))
  have hb : r ≤ 1 := sub_le_self _ (exp_nonneg _)
  change ‖meshFactor M x l a J t n y - 1‖ ≤ z
  rw [meshFactor_eq, show ((1-r*z : ℝ) : ℂ) - 1 = -↑(r*z) by push_cast; ring,
    norm_neg,Complex.norm_of_nonneg (mul_nonneg hr (cell_nonneg ..))]
  exact mul_le_of_le_one_left (cell_nonneg ..) hb

theorem meshFactor_prior (h₀ : 0 ≤ l) (ha : l ≤ a) (n : ℕ) (hn : a ≤ population n) :
    (∫ y, meshFactor M x l a J t n y ∂M.prior) =
      ↑(1 + (-(a-l) * (1-exp (-meshLog M x J t 0))) / population n : ℝ) := by
  have hp : 0 < population n := by unfold population; positivity
  have hi : Integrable (meshCell M l a n) M.prior :=
    .of_bound (meshCell_measurable M l a n).aestronglyMeasurable 1 (ae_of_all _ (meshCell_bound M l a n))
  simp_rw [meshFactor_eq]
  rw [integral_complex_ofReal,integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul,
    meshCell_prior M h₀ ha n hn,
    integral_const,probReal_univ,one_smul]
  congr 1
  ring

/-- The deterministic prefactor and the N independent initial factors give
the immigration and initial contributions, respectively. -/
theorem meshFlow_centre (h₀ : 0 ≤ l) (ha : l ≤ a) :
    Tendsto (fun n => meshCoeff M x (a-l) J t n *
      (∫ y, meshFactor M x l a J t n y ∂M.prior)^(n+2)) atTop
        (𝓝 (Real.exp (-meshImm M x (a-l) J t 0 - (a-l)*(1 - Real.exp (-meshLog M x J t 0))) : ℂ)) := by
  let q := -(a-l) * (1 - exp (-meshLog M x J t 0))
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have h := (Real.tendsto_one_add_div_pow_exp q).comp (tendsto_add_atTop_nat 2)
  have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp h).const_mul
    (Real.exp (-meshImm M x (a-l) J t 0) : ℂ)
  rw [← Complex.ofReal_mul, ← Real.exp_add, show -meshImm M x (a-l) J t 0 + q =
    -meshImm M x (a-l) J t 0 - (a-l)*(1-exp (-meshLog M x J t 0)) by unfold q; ring] at hc
  refine hc.congr' ?_
  filter_upwards [hN.eventually (eventually_ge_atTop a)] with n hn
  rw [meshFactor_prior M x l a J t h₀ ha n hn]
  simp only [Function.comp_apply,meshCoeff,q,Complex.ofReal_pow,population,Nat.cast_add,Nat.cast_ofNat]

end ParticleReview.Shrinking
