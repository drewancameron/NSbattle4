module

public import ParticleAdaptiveInnovation

/-! # Adaptive innovations with varying deterministic tests

For an arbitrary Borel parameter the actual selected survivor kernel is
evaluated on that parameter's run. Each test needs only its own bound.
ParticleAdaptiveNoise sums over the completed indices to obtain the
diagonal substitutions of G2T.53–57. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

/-- Joint Borel evaluation at a fixed event, including the conditional
mean under the selection made at that event. -/
theorem measurable_birthInnovation_param {A : Type*} [MeasurableSpace A]
    (n j : ℕ) {ω : A → Noise M.toSamplerData n} (hω : Measurable ω)
    {f : A → Point d → ℝ} (hf : Measurable (Function.uncurry f))
    (bf : ∀ a, ∃ B : ℝ, ∀ x, |f a x| ≤ B) :
    Measurable (fun a => S.birthInnovation n j (f a) (ω a)) := by
  let p (a : A) := (S.live n (ω a) j,((ω a).2 j).1)
  have hp : Measurable p :=
    ((S.measurable_live n j).comp hω).prodMk (((measurable_pi_apply j).comp hω.snd).fst)
  let K := (S.survivorKernel n j).comap p hp
  have he (a) : S.predict n j (f a) (ω a) = ∫ y, f a y ∂K a :=
    S.predict_eq_integral n j hf.of_uncurry_left (bf a).choose_spec (ω a)
  simp only [birthInnovation,he]
  exact (hf.comp (measurable_id.prodMk ((S.measurable_birth n (j+1)).comp hω))).sub
    (hf.stronglyMeasurable.integral_kernel_prod_right (κ := K)).measurable

end ParticleReview.AdaptiveRule
