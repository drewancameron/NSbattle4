module

public import ParticleMeshExponent
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Quadratic expansion of the proposed Laplace exponent at zero

The two integral identities for the first and second moments of
`meshScale` enter as hypotheses. With them the exponent equals
`u - u²/2 · rareCoefficient` up to `u³` for every `u ≥ 0`. The statement
is analytical and says nothing about the law of a rank total. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (x : Point d)

theorem meshExponent_scale_pos (s : ℝ) : 0 < meshScale M x s := Real.exp_pos _

theorem meshExponent_scale_le (s : ℝ) : meshScale M x s ≤ Real.exp (-s) := by
  unfold meshScale
  apply Real.exp_le_exp.mpr
  have h : 0 ≤ ∫ v in Ioi s, 1 - rareHolding M v x :=
    integral_nonneg fun v => sub_nonneg.mpr (rareHolding_mem_Icc M v x).2
  linarith

theorem meshExponent_scale_le_one {s : ℝ} (hs : 0 ≤ s) : meshScale M x s ≤ 1 :=
  (meshExponent_scale_le M x s).trans (Real.exp_le_one_iff.mpr (by linarith))

theorem meshExponent_scale_measurable : Measurable (meshScale M x) := by
  have hm : Measurable (fun v => rareHolding M v x) := (measurable_rareHolding M).of_uncurry_right
  have hg : Measurable (fun q : ℝ × ℝ =>
      (Ioi q.1).indicator (fun v => 1 - rareHolding M v x) q.2) := by
    simp only [indicator,mem_Ioi]
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (measurable_const.sub (hm.comp measurable_snd)) measurable_const
  have hi : Measurable (fun s => ∫ v in Ioi s, 1 - rareHolding M v x) := by
    simp_rw [← integral_indicator measurableSet_Ioi]
    exact hg.stronglyMeasurable.integral_prod_right'.measurable
  unfold meshScale
  exact Real.measurable_exp.comp (measurable_id.neg.sub hi)

/-- The birth weight times any measurable factor dominated by a multiple
of `meshScale` is integrable on the positive half-line. -/
theorem meshExponent_weight_integrable {G : ℝ → ℝ} (hG : Measurable G) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ s, 0 < s → |G s| ≤ K * meshScale M x s) :
    IntegrableOn (fun s => Real.exp s * (1 - rareHolding M s x) * G s) (Ioi 0) := by
  obtain ⟨C, hC, hT⟩ := rareHolding_tail M
  have hm : Measurable (fun v => rareHolding M v x) := (measurable_rareHolding M).of_uncurry_right
  refine Integrable.mono' (Integrable.const_mul (integrableOn_exp_neg_Ioi 0) (C * K))
    ((Real.measurable_exp.mul (measurable_const.sub hm)).mul hG).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : (0:ℝ) < s := hs
  have h0 : 0 ≤ 1 - rareHolding M s x := sub_nonneg.mpr (rareHolding_mem_Icc M s x).2
  have h1 : Real.exp s * (1 - rareHolding M s x) ≤ C := by
    have h := hT s hs'.le x
    rw [r] at h
    calc Real.exp s * (1 - rareHolding M s x) ≤ Real.exp s * (C * Real.exp (-s)) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos s).le
      _ = C := by
          rw [mul_comm C, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (Real.exp_pos s).le h0)]
  calc Real.exp s * (1 - rareHolding M s x) * |G s| ≤ C * (K * meshScale M x s) :=
        mul_le_mul h1 (hb s hs') (abs_nonneg _) hC
    _ ≤ C * (K * Real.exp (-s)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (meshExponent_scale_le M x s) hK) hC
    _ = C * K * Real.exp (-s) := by ring

/-- `t/(1+t) = t - t² + t³/(1+t)` at `t = u * meshScale`. -/
theorem meshExponent_loss_eq {u : ℝ} (hu : 0 ≤ u) (s : ℝ) :
    meshLoss M x u s = u * meshScale M x s - u ^ 2 * (meshScale M x s) ^ 2
      + (u * meshScale M x s) ^ 3 / (1 + u * meshScale M x s) := by
  have hp : 0 < 1 + u * meshScale M x s := by
    have := mul_nonneg hu (meshExponent_scale_pos M x s).le
    linarith
  unfold meshLoss
  field_simp
  ring

theorem meshExponent_cubic_bound {u : ℝ} (hu : 0 ≤ u) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ (u * meshScale M x s) ^ 3 / (1 + u * meshScale M x s) ∧
    (u * meshScale M x s) ^ 3 / (1 + u * meshScale M x s) ≤ u ^ 3 * meshScale M x s := by
  have hc := meshExponent_scale_pos M x s
  have hc1 := meshExponent_scale_le_one M x hs
  have ht : 0 ≤ u * meshScale M x s := mul_nonneg hu hc.le
  have hp : 0 < 1 + u * meshScale M x s := by linarith
  refine ⟨div_nonneg (pow_nonneg ht 3) hp.le, ?_⟩
  rw [div_le_iff₀ hp]
  have h3 : (meshScale M x s) ^ 3 ≤ meshScale M x s := by
    calc (meshScale M x s) ^ 3 = meshScale M x s * (meshScale M x s) ^ 2 := by ring
      _ ≤ meshScale M x s * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hc.le hc1) hc.le
      _ = meshScale M x s := mul_one _
  have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu 3
  have hn : 0 ≤ u ^ 3 * meshScale M x s := mul_nonneg hu3 hc.le
  calc (u * meshScale M x s) ^ 3 = u ^ 3 * (meshScale M x s) ^ 3 := by ring
    _ ≤ u ^ 3 * meshScale M x s := mul_le_mul_of_nonneg_left h3 hu3
    _ ≤ u ^ 3 * meshScale M x s * (1 + u * meshScale M x s) := by
        nlinarith [mul_nonneg hn ht]

/-- Quadratic expansion at zero from above with an explicit cubic error.
The hypotheses are the first and second moment identities of `meshScale`. -/
theorem meshExponent_taylor
    (h1 : meshScale M x 0 +
      (∫ s in Ioi 0, Real.exp s * (1 - rareHolding M s x) * meshScale M x s) = 1)
    (h2 : 2 * ((meshScale M x 0) ^ 2 +
      (∫ s in Ioi 0, Real.exp s * (1 - rareHolding M s x) * (meshScale M x s) ^ 2)) =
        rareCoefficient M x)
    {u : ℝ} (hu : 0 ≤ u) :
    |meshExponent M x u - u + (u ^ 2 / 2) * rareCoefficient M x| ≤ u ^ 3 := by
  have hcm := meshExponent_scale_measurable M x
  have hw (s : ℝ) : 0 ≤ Real.exp s * (1 - rareHolding M s x) :=
    mul_nonneg (Real.exp_pos s).le (sub_nonneg.mpr (rareHolding_mem_Icc M s x).2)
  have hI1 : IntegrableOn
      (fun s => Real.exp s * (1 - rareHolding M s x) * meshScale M x s) (Ioi 0) :=
    meshExponent_weight_integrable M x hcm zero_le_one fun s _ => by
      rw [abs_of_pos (meshExponent_scale_pos M x s), one_mul]
  have hI2 : IntegrableOn
      (fun s => Real.exp s * (1 - rareHolding M s x) * (meshScale M x s) ^ 2) (Ioi 0) :=
    meshExponent_weight_integrable M x (hcm.pow_const 2) zero_le_one fun s hs => by
      have hc := meshExponent_scale_pos M x s
      rw [abs_of_pos (pow_pos hc 2), one_mul]
      calc (meshScale M x s) ^ 2 = meshScale M x s * meshScale M x s := sq _
        _ ≤ meshScale M x s * 1 :=
            mul_le_mul_of_nonneg_left (meshExponent_scale_le_one M x hs.le) hc.le
        _ = meshScale M x s := mul_one _
  have hIR : IntegrableOn (fun s => Real.exp s * (1 - rareHolding M s x) *
      ((u * meshScale M x s) ^ 3 / (1 + u * meshScale M x s))) (Ioi 0) :=
    meshExponent_weight_integrable M x
      (((hcm.const_mul u).pow_const 3).div (measurable_const.add (hcm.const_mul u)))
      (pow_nonneg hu 3) fun s hs => by
        have hb := meshExponent_cubic_bound M x hu hs.le
        rw [abs_of_nonneg hb.1]
        exact hb.2
  have hfun : (fun s => Real.exp s * (1 - rareHolding M s x) * meshLoss M x u s) =
      fun s => (u * (Real.exp s * (1 - rareHolding M s x) * meshScale M x s) -
        u ^ 2 * (Real.exp s * (1 - rareHolding M s x) * (meshScale M x s) ^ 2)) +
        Real.exp s * (1 - rareHolding M s x) *
          ((u * meshScale M x s) ^ 3 / (1 + u * meshScale M x s)) := by
    funext s
    rw [meshExponent_loss_eq M x hu s]
    ring
  have hE : meshExponent M x u =
      u * (meshScale M x 0 +
        (∫ s in Ioi 0, Real.exp s * (1 - rareHolding M s x) * meshScale M x s)) -
      u ^ 2 * ((meshScale M x 0) ^ 2 +
        (∫ s in Ioi 0, Real.exp s * (1 - rareHolding M s x) * (meshScale M x s) ^ 2)) +
      ((u * meshScale M x 0) ^ 3 / (1 + u * meshScale M x 0) +
        ∫ s in Ioi 0, Real.exp s * (1 - rareHolding M s x) *
          ((u * meshScale M x s) ^ 3 / (1 + u * meshScale M x s))) := by
    have hA : Integrable
        (fun s => u * (Real.exp s * (1 - rareHolding M s x) * meshScale M x s))
        (volume.restrict (Ioi 0)) := Integrable.const_mul hI1 u
    have hB : Integrable
        (fun s => u ^ 2 * (Real.exp s * (1 - rareHolding M s x) * (meshScale M x s) ^ 2))
        (volume.restrict (Ioi 0)) := Integrable.const_mul hI2 (u ^ 2)
    have hAB : Integrable
        (fun s => u * (Real.exp s * (1 - rareHolding M s x) * meshScale M x s) -
          u ^ 2 * (Real.exp s * (1 - rareHolding M s x) * (meshScale M x s) ^ 2))
        (volume.restrict (Ioi 0)) := hA.sub hB
    unfold meshExponent
    rw [hfun, integral_add hAB hIR, integral_sub hA hB,
      integral_const_mul, integral_const_mul, meshExponent_loss_eq M x hu 0]
    ring
  have hR0 := meshExponent_cubic_bound M x hu (le_refl (0:ℝ))
  have hIR0 : 0 ≤ ∫ s in Ioi 0, Real.exp s * (1 - rareHolding M s x) *
      ((u * meshScale M x s) ^ 3 / (1 + u * meshScale M x s)) :=
    setIntegral_nonneg measurableSet_Ioi fun s hs =>
      mul_nonneg (hw s) (meshExponent_cubic_bound M x hu (le_of_lt hs)).1
  have hIRle : (∫ s in Ioi 0, Real.exp s * (1 - rareHolding M s x) *
      ((u * meshScale M x s) ^ 3 / (1 + u * meshScale M x s))) ≤
      u ^ 3 * ∫ s in Ioi 0, Real.exp s * (1 - rareHolding M s x) * meshScale M x s := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hIR (Integrable.const_mul hI1 (u ^ 3)) measurableSet_Ioi
      fun s hs => ?_
    calc Real.exp s * (1 - rareHolding M s x) *
          ((u * meshScale M x s) ^ 3 / (1 + u * meshScale M x s))
        ≤ Real.exp s * (1 - rareHolding M s x) * (u ^ 3 * meshScale M x s) :=
          mul_le_mul_of_nonneg_left (meshExponent_cubic_bound M x hu (le_of_lt hs)).2 (hw s)
      _ = u ^ 3 * (Real.exp s * (1 - rareHolding M s x) * meshScale M x s) := by ring
  have h3 : u ^ 3 * (meshScale M x 0 +
      (∫ s in Ioi 0, Real.exp s * (1 - rareHolding M s x) * meshScale M x s)) = u ^ 3 := by
    rw [h1, mul_one]
  have he : meshExponent M x u - u + (u ^ 2 / 2) * rareCoefficient M x =
      (u * meshScale M x 0) ^ 3 / (1 + u * meshScale M x 0) +
        ∫ s in Ioi 0, Real.exp s * (1 - rareHolding M s x) *
          ((u * meshScale M x s) ^ 3 / (1 + u * meshScale M x s)) := by
    rw [hE, ← h2, h1]
    ring
  rw [he, abs_of_nonneg (add_nonneg hR0.1 hIR0)]
  linarith [hR0.2]

end ParticleReview.Shrinking
