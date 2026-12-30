module

public import RefreshOperator
import all RefreshBalance

/-! # Strict-cut invariance for a reversible move on an arbitrary state space

A prior-reversible Markov move whose destination is kept only when it passes
the strict cut `z < a`, with the seed retained otherwise, preserves the
unnormalised prior restricted to that cut. The state space, the rank function
and the cutoff are arbitrary. Accepted pairs inside the cut are reversed by
detailed balance, and rejections contribute the seed value. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Slice

/-- Strict censoring of a `π`-reversible Markov move preserves the
unnormalised restriction of `π` to `{z < a}`, for every real cutoff (even an
empty cut) and every bounded measurable test. -/
theorem strict_invariant {X : Type} [MeasurableSpace X] {π : Measure X}
    [IsProbabilityMeasure π] {R : Kernel X X} [IsMarkovKernel R]
    (hr : R.IsReversible π) {z f : X → ℝ} (hz : Measurable z) (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (a : ℝ) :
    (∫ x in {x | z x < a}, ∫ y, f (if z y < a then y else x) ∂R x ∂π) =
      ∫ x in {x | z x < a}, f x ∂π := by
  let A := {x | z x < a}
  have hA : MeasurableSet A := measurableSet_lt hz measurable_const
  let ρ := π ⊗ₘ R
  let F := fun p : X × X => f (if z p.2 < a then p.2 else p.1)
  let G := fun p : X × X => f p.1
  have hF : Integrable F ρ :=
    .of_bound (hf.comp (Measurable.ite (hA.preimage measurable_snd) measurable_snd
      measurable_fst)).aestronglyMeasurable B (ae_of_all _ fun p => hb _)
  have hmG : Measurable G := hf.comp measurable_fst
  have hG : Integrable G ρ :=
    .of_bound hmG.aestronglyMeasurable B (ae_of_all _ fun p => hb _)
  have hacc : (∫ p in A ×ˢ A, F p ∂ρ) = ∫ p in A ×ˢ A, G p ∂ρ := by
    have hswap : Prod.swap ⁻¹' (A ×ˢ A) = A ×ˢ A := by ext p; exact and_comm
    have he := setIntegral_map (hA.prod hA) hmG.aestronglyMeasurable
      (measurable_swap.aemeasurable (μ := ρ))
    rw [hswap, show ρ.map Prod.swap = ρ from reversible_swap hr] at he
    exact (setIntegral_congr_fun (hA.prod hA) (show EqOn F (fun p => G (Prod.swap p))
      (A ×ˢ A) from fun p hp => congrArg f (ite_eq_left hp.2))).trans he.symm
  have hrej : (∫ p in A ×ˢ Aᶜ, F p ∂ρ) = ∫ p in A ×ˢ Aᶜ, G p ∂ρ :=
    setIntegral_congr_fun (hA.prod hA.compl) fun p hp => congrArg f (ite_eq_right hp.2)
  have hsplit : A ×ˢ (univ : Set X) = A ×ˢ A ∪ A ×ˢ Aᶜ := by
    rw [← prod_union, union_compl_self]
  have hd : Disjoint (A ×ˢ A) (A ×ˢ Aᶜ) :=
    disjoint_left.mpr fun _ hp hq => hq.2 hp.2
  have he : (∫ p in A ×ˢ univ, F p ∂ρ) = ∫ p in A ×ˢ univ, G p ∂ρ := by
    rw [hsplit, setIntegral_union hd (hA.prod hA.compl) hF.integrableOn hF.integrableOn,
      setIntegral_union hd (hA.prod hA.compl) hG.integrableOn hG.integrableOn, hacc, hrej]
  rw [Measure.setIntegral_compProd hA MeasurableSet.univ hF.integrableOn,
    Measure.setIntegral_compProd hA MeasurableSet.univ hG.integrableOn] at he
  simpa only [A, F, G, Measure.restrict_univ, integral_const, probReal_univ, one_smul] using he

end ParticleReview.Slice
