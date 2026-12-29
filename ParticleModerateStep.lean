module

public import ParticleModerateTaylor
public import BirthBracket

/-! # A weighted exponential estimate with conditional centering -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real NestedSampling
namespace ParticleReview.Moderate

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {u B ε : ℝ}

theorem weighted_step (ht : Sandwich B ε u) {W Z V : Ω → ℝ}
    (hi : Integrable W μ) (hp : ∀ ω, 0 ≤ W ω)
    (hz : Measurable Z) (hv : Measurable V)
    (bz : ∀ ω, |Z ω| ≤ B) (bv : ∀ ω, |V ω| ≤ B)
    (h0 : (∫ ω, W ω * Z ω ∂μ) = 0)
    (h2 : (∫ ω, W ω * (Z ω * Z ω) ∂μ) = ∫ ω, W ω * V ω ∂μ) :
    let T := fun ω => W ω * exp (u*Z ω-u^2/2*V ω)
    Integrable T μ ∧
    exp (-ε*u^2) * (∫ ω, W ω ∂μ) ≤ (∫ ω, T ω ∂μ) ∧
    (∫ ω, T ω ∂μ) ≤ exp (ε*u^2) * (∫ ω, W ω ∂μ) := by
  intro T
  have hj : Integrable T μ := by
    apply hi.mul_bdd (((hz.const_mul u).sub (hv.const_mul (u^2/2))).exp.aestronglyMeasurable)
      (c := exp (|u| * B + |u^2/2| * B))
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
    apply (le_abs_self _).trans ((abs_sub ..).trans _)
    rw [abs_mul,abs_mul]
    gcongr <;> first | apply bz | apply bv
  have i1 := hi.mul_bdd hz.aestronglyMeasurable (ae_of_all _ bz)
  have i2 : Integrable (fun ω => W ω * (Z ω * Z ω)) μ := hi.mul_bdd (hz.mul hz).aestronglyMeasurable
    (ae_of_all _ (fun ω => show ‖Z ω * Z ω‖ ≤ B*B by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_self_le_mul_self (abs_nonneg _) (bz ω)))
  have iv := hi.mul_bdd hv.aestronglyMeasurable (ae_of_all _ bv)
  let A (a : ℝ) (ω : Ω) := a*W ω + (u*(W ω*Z ω) +
    u^2/2*(W ω*(Z ω*Z ω)-W ω*V ω))
  have ia a : Integrable (A a) μ :=
    (hi.const_mul a).add ((i1.const_mul u).add ((i2.sub iv).const_mul _))
  have ha a : (∫ ω, A a ω ∂μ) = a * ∫ ω, W ω ∂μ := by
    unfold A
    have ic : Integrable (fun ω => W ω*(Z ω*Z ω)-W ω*V ω) μ := i2.sub iv
    have id : Integrable (fun ω => u*(W ω*Z ω)+u^2/2*(W ω*(Z ω*Z ω)-W ω*V ω)) μ :=
      (i1.const_mul _).add (ic.const_mul _)
    rw [integral_add (hi.const_mul _) id,
      integral_add (i1.const_mul _) (ic.const_mul _), integral_const_mul,
      integral_const_mul,integral_const_mul,integral_sub i2 iv,h0,h2]
    ring
  have eq a ω : A a ω = W ω * (a + correction u (Z ω) (V ω)) := by
    unfold A correction
    ring
  refine ⟨hj, (ha _).symm.le.trans (integral_mono (ia _) hj ?_),
    (integral_mono hj (ia _) ?_).trans_eq (ha _)⟩
  · intro ω
    rw [eq]
    exact mul_le_mul_of_nonneg_left (ht _ _ (bz ω) (bv ω)).1 (hp ω)
  · intro ω
    rw [eq]
    exact mul_le_mul_of_nonneg_left (ht _ _ (bz ω) (bv ω)).2 (hp ω)

theorem weighted_conditional {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    [IsProbabilityMeasure μ] {W Z V : Ω → ℝ} (hw : Measurable[m] W) (hi : Integrable W μ)
    (hz : Measurable[mΩ] Z) (bz : ∀ ω, |Z ω| ≤ B) (he : μ[Z | m] =ᵐ[μ] V) :
    (∫ ω, W ω * Z ω ∂μ) = ∫ ω, W ω * V ω ∂μ := by
  have iz : Integrable Z μ := Integrable.of_bound hz.aestronglyMeasurable B (ae_of_all μ bz)
  have iwz := hi.mul_bdd hz.aestronglyMeasurable (ae_of_all _ bz)
  rw [← integral_condExp hm]
  apply integral_congr_ae
  refine (condExp_mul_of_stronglyMeasurable_left hw.stronglyMeasurable iwz iz).trans ?_
  filter_upwards [he] with ω he'
  exact congrArg (W ω * ·) he'

end ParticleReview.Moderate
