module

public import RefreshOperator
import RefreshRegularity

/-! # Invariance of the strict prior cut for ordered refreshment moves

Detailed balance on the whole prior reverses the accepted pairs inside the
cut. Rejections contribute the original seed value. Iteration needs only
invariance of each censored move.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace NestedSampling
variable {d : ℕ}

private theorem reversible_swap {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {R : Kernel α α} [IsMarkovKernel R] (hR : R.IsReversible μ) :
    (μ ⊗ₘ R).map Prod.swap = μ ⊗ₘ R := by
  apply Measure.ext_prod
  intro s t hs ht
  have he : Prod.swap ⁻¹' (s ×ˢ t) = t ×ˢ s := by
    ext p
    exact and_comm
  rw [Measure.map_apply measurable_swap (hs.prod ht), he,
    Measure.compProd_apply_prod ht hs, Measure.compProd_apply_prod hs ht, hR ht hs]

/-- Strict censoring of a prior-reversible Markov move preserves the
unnormalized constrained prior, for every real cutoff (even an empty cut). -/
theorem setIntegral_refreshStep (M : Model d) (R : Kernel (Point d) (Point d))
    [IsMarkovKernel R] (hR : R.IsReversible M.prior) (a : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ x in {x | M.mass x < a}, refreshStep M R a f x ∂M.prior) =
      ∫ x in {x | M.mass x < a}, f x ∂M.prior := by
  let A := {x | M.mass x < a}
  have hA : MeasurableSet A := measurableSet_lt M.measurable_mass measurable_const
  let ρ := M.prior ⊗ₘ R
  let F := fun p : Point d × Point d => if M.mass p.2 < a then f p.2 else f p.1
  let G := fun p : Point d × Point d => f p.1
  have hF : Integrable F ρ := by
    refine .of_bound (Measurable.ite (hA.preimage measurable_snd) (hf.comp measurable_snd)
      (hf.comp measurable_fst)).aestronglyMeasurable B (ae_of_all _ fun p => ?_)
    unfold F
    split <;> exact hb _
  have hmG : Measurable G := hf.comp measurable_fst
  have hG : Integrable G ρ :=
    .of_bound hmG.aestronglyMeasurable B (ae_of_all _ fun p => hb _)
  have hacc : (∫ p in A ×ˢ A, F p ∂ρ) = ∫ p in A ×ˢ A, G p ∂ρ := by
    have hswap : Prod.swap ⁻¹' (A ×ˢ A) = A ×ˢ A := by ext p; exact and_comm
    have he := setIntegral_map (hA.prod hA) hmG.aestronglyMeasurable
      (measurable_swap.aemeasurable (μ := ρ))
    rw [hswap, show ρ.map Prod.swap = ρ from reversible_swap hR] at he
    exact (setIntegral_congr_fun (hA.prod hA) (show EqOn F (fun p => G (Prod.swap p))
      (A ×ˢ A) from fun p hp => ite_eq_left hp.2)).trans he.symm
  have hrej : (∫ p in A ×ˢ Aᶜ, F p ∂ρ) = ∫ p in A ×ˢ Aᶜ, G p ∂ρ :=
    setIntegral_congr_fun (hA.prod hA.compl) fun p hp => ite_eq_right hp.2
  have hsplit : A ×ˢ (univ : Set (Point d)) = A ×ˢ A ∪ A ×ˢ Aᶜ := by
    rw [← prod_union,union_compl_self]
  have hd : Disjoint (A ×ˢ A) (A ×ˢ Aᶜ) :=
    disjoint_left.mpr fun _ hp hq => hq.2 hp.2
  have he : (∫ p in A ×ˢ univ, F p ∂ρ) = ∫ p in A ×ˢ univ, G p ∂ρ := by
    rw [hsplit, setIntegral_union hd (hA.prod hA.compl) hF.integrableOn hF.integrableOn,
      setIntegral_union hd (hA.prod hA.compl) hG.integrableOn hG.integrableOn, hacc, hrej]
  rw [Measure.setIntegral_compProd hA MeasurableSet.univ hF.integrableOn,
    Measure.setIntegral_compProd hA MeasurableSet.univ hG.integrableOn] at he
  simpa only [A,F,G,refreshStep,Measure.restrict_univ,integral_const,probReal_univ,one_smul] using he

/-- Any fixed ordered list of prior-reversible Markov moves preserves the
same strict cut. No pair of factors is required to commute. -/
theorem setIntegral_refreshProduct (M : Model d) (Rs : List (Kernel (Point d) (Point d)))
    (hRs : ∀ R ∈ Rs, IsMarkovKernel R) (hrev : ∀ R ∈ Rs, R.IsReversible M.prior)
    (a : ℝ) {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ x in {x | M.mass x < a}, refreshProduct M Rs a f x ∂M.prior) =
      ∫ x in {x | M.mass x < a}, f x ∂M.prior := by
  induction Rs with
  | nil => rfl
  | cons R Rs ih =>
    obtain ⟨hR,hRs⟩ := List.forall_mem_cons.mp hRs
    obtain ⟨hr,hrev⟩ := List.forall_mem_cons.mp hrev
    exact (setIntegral_refreshStep M R hr a (measurable_refreshProduct M Rs hRs a hf)
      (abs_refreshProduct_le M Rs hRs a hb)).trans (ih hRs hrev)

/-- At the deterministic cut, the ordered replacement has the same live mean
as the input. This is the cancellation used in the fluid drift. -/
theorem fluidLiveMean_refreshProduct (M : Model d) (Rs : List (Kernel (Point d) (Point d)))
    (hRs : ∀ R ∈ Rs, IsMarkovKernel R) (hrev : ∀ R ∈ Rs, R.IsReversible M.prior)
    (t : ℝ) {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    fluidLiveMean M t (refreshProduct M Rs (r t) f) = fluidLiveMean M t f := by
  have he := setIntegral_refreshProduct M Rs hRs hrev (r t) hf hb
  have hs : MeasurableSet {x | M.mass x < r t} :=
    measurableSet_lt M.measurable_mass measurable_const
  rw [← integral_indicator hs, ← integral_indicator hs] at he
  exact congrArg (fun z : ℝ => z / r t) he

end NestedSampling
