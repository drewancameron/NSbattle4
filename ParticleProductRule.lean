module

public import ParticleSupportedEquation
public import ParticleSupportedMean
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # The product rule for two supported responses

Absolute continuity is used at each fixed position. The exceptional times
may depend on the position and the two terminal tests. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview

variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {f g : Point d → ℝ} {b c t C D : ℝ}

private theorem weighted_product {A B F G : ℝ → ℝ} (hb : 0 ≤ b)
    (hF : IntervalIntegrable F volume 0 b) (hG : IntervalIntegrable G volume 0 b)
    (hA : ∀ u ∈ Icc 0 b, A u = A 0 - ∫ s in 0..u, F s)
    (hB : ∀ u ∈ Icc 0 b, B u = B 0 - ∫ s in 0..u, G s) :
    (∫ s in Ioo 0 b, Real.exp s * (A s * B s - A s * G s - B s * F s)) =
      Real.exp b * (A b * B b) - A 0 * B 0 := by
  let U u := A 0 - ∫ s in 0..u, F s
  let V u := B 0 - ∫ s in 0..u, G s
  have hU : AbsolutelyContinuousOnInterval U 0 b :=
    (contDiffOn_const.absolutelyContinuousOnInterval).sub
      (hF.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have hV : AbsolutelyContinuousOnInterval V 0 b :=
    (contDiffOn_const.absolutelyContinuousOnInterval).sub
      (hG.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have hE : AbsolutelyContinuousOnInterval Real.exp 0 b :=
    (show ContDiffOn ℝ 1 Real.exp (uIcc 0 b) by fun_prop).absolutelyContinuousOnInterval
  have hprod := hE.fun_mul (hU.fun_mul hV)
  have he : ∀ᵐ u, u ∈ uIoc 0 b → deriv (fun v => Real.exp v * (U v * V v)) u =
      Real.exp u * (A u * B u - A u * G u - B u * F u) := by
    filter_upwards [hF.ae_hasDerivAt_integral,hG.ae_hasDerivAt_integral] with u hu hv hut
    have hu' := uIoc_subset_uIcc hut
    have h₁ : HasDerivAt U (-(F u)) u :=
      (hu hu' 0 (by simp)).const_sub (A 0)
    have h₂ : HasDerivAt V (-(G u)) u :=
      (hv hu' 0 (by simp)).const_sub (B 0)
    rw [uIcc_of_le hb] at hu'
    convert ((Real.hasDerivAt_exp u).mul (h₁.mul h₂)).deriv using 1
    rw [hA _ hu',hB _ hu']
    simp only [Pi.mul_apply, U, V]
    ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
    ← intervalIntegral.integral_congr_ae he, hprod.integral_deriv_eq_sub,
    hA b ⟨hb,le_rfl⟩, hB b ⟨hb,le_rfl⟩]
  simp [U,V]

private theorem supported_primitive (hb : 0 ≤ b) (hbt : b ≤ t)
    (hz : ∀ x, r t ≤ M.mass x → f x = 0) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ C) (x : Point d) :
    let A s := refreshBackward M S.moves s t f
    let F s := supportedStep S s (A s) x
    IntervalIntegrable F volume 0 b ∧
    ∀ u ∈ Icc 0 b, A u x = A 0 x - ∫ s in 0..u, F s := by
  intro A F
  have hI (u) (hu : 0 ≤ u) (hut : u ≤ t) : IntervalIntegrable F volume u t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hut).mpr
      (integrableOn_backward_supported S hu hz hf bf x)
  have h0 := hI 0 le_rfl (hb.trans hbt)
  have h (u) (hu : 0 ≤ u) (hut : u ≤ t) : A u x = f x + ∫ s in u..t, F s := by
    rw [intervalIntegral.integral_of_le hut, integral_Ioc_eq_integral_Ioo]
    exact backward_supported_eq_first S hu hut hz hf bf x
  refine ⟨h0.trans (hI b hb hbt).symm, ?_⟩
  intro u hu
  have hut := hu.2.trans hbt
  have hi := hI u hu.1 hut
  rw [h _ hu.1 hut, h 0 le_rfl (hb.trans hbt),
    ← intervalIntegral.integral_add_adjacent_intervals (h0.trans hi.symm) hi]
  ring

def pairDerivative (s : ℝ) (A B : Point d → ℝ) (x : Point d) : ℝ :=
  Real.exp s * (A x * B x - A x * supportedStep S s B x - B x * supportedStep S s A x)

/-- Integrated product rule for terminal times b and c, b ≤ c. -/
theorem backward_product_rule (hb : 0 ≤ b) (hbc : b ≤ c)
    (zf : ∀ x, r b ≤ M.mass x → f x = 0) (zg : ∀ x, r c ≤ M.mass x → g x = 0)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D)
    (x : Point d) :
    let A s := refreshBackward M S.moves s b f
    let B s := refreshBackward M S.moves s c g
    (∫ s in Ioo 0 b, pairDerivative S s (A s) (B s) x) =
      Real.exp b * (A b x * B b x) - A 0 x * B 0 x := by
  intro A B
  obtain ⟨hF,hA⟩ := supported_primitive S hb le_rfl zf hf bf x
  obtain ⟨hG,hB⟩ := supported_primitive S hb hbc zg hg bg x
  exact weighted_product (A := fun u => A u x) (B := fun u => B u x) hb hF hG hA hB

open EvidenceBounds

private theorem bb_step {s : ℝ → ℝ} (hs : Measurable s)
    {A : ℝ → Point d → ℝ} (hA : BB (Function.uncurry A)) :
    BB (fun p : ℝ × Point d => supportedStep S (s p.1) (A p.1) p.2) := by
  obtain ⟨B,hB⟩ := hA.bound
  exact ⟨measurable_supportedStep_family S hs hA.meas, B,
    fun p => abs_supportedStep_le S (s p.1) (fun x => hB (p.1,x)) p.2⟩

private theorem bb_pairDerivative {s : ℝ → ℝ} (hs : Measurable s)
    (hsb : ∀ u, s u ≤ b) {A B : ℝ → Point d → ℝ}
    (hA : BB (Function.uncurry A)) (hB : BB (Function.uncurry B)) :
    BB (fun p : ℝ × Point d => pairDerivative S (s p.1) (A p.1) (B p.1) p.2) := by
  have hE : BB (fun p : ℝ × Point d => Real.exp (s p.1)) :=
    ⟨Real.measurable_exp.comp (hs.comp measurable_fst), Real.exp b, fun p =>
      (abs_of_pos (Real.exp_pos _)).trans_le (Real.exp_le_exp.mpr (hsb p.1))⟩
  exact hE.mul (((hA.mul hB).sub (hA.mul (bb_step S hs hB))).sub (hB.mul (bb_step S hs hA)))

/-- Joint integrability justifies swapping prior and time after the product rule. -/
theorem integrable_pairDerivative (hb : 0 ≤ b) (hbc : b ≤ c)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    Integrable (fun p : ℝ × Point d => pairDerivative S p.1
      (refreshBackward M S.moves p.1 b f) (refreshBackward M S.moves p.1 c g) p.2)
        ((volume.restrict (Ioo 0 b)).prod M.prior) := by
  let s (u : ℝ) := max 0 (min b u)
  have hs : Measurable s := measurable_const.max (measurable_const.min measurable_id)
  have hs0 (u) : 0 ≤ s u := le_max_left ..
  have hsb (u) : s u ≤ b := max_le hb (min_le_left ..)
  let A u := refreshBackward M S.moves (s u) b f
  let B u := refreshBackward M S.moves (s u) c g
  have hA : BB (Function.uncurry A) := refreshResponse M S.moves S.markov_moves hs
    measurable_const hs0 (fun _ => hbc) (f := fun _ => f)
    ⟨hf.comp measurable_snd, C, fun p => bf p.2⟩
  have hB : BB (Function.uncurry B) := refreshResponse M S.moves S.markov_moves hs
    measurable_const hs0 (fun _ => le_rfl) (f := fun _ => g)
    ⟨hg.comp measurable_snd, D, fun p => bg p.2⟩
  obtain ⟨hm,L,hL⟩ := bb_pairDerivative S hs hsb hA hB
  apply (Integrable.of_bound hm.aestronglyMeasurable L (ae_of_all _ hL)).congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
    with p hp
  simp only [A, B, s, min_eq_right hp.2.le, max_eq_right hp.1.le]

end ParticleReview
