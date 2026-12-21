module

public import ParticleScaleKernel
import all RefreshBalance
import FluidTrim

/-! # Target B. Lower quadratic bounds for repeated censored moves

The same prior-reversible kernel is used for all attempts at one time.
Swapping the first factor to the other slot removes two powers at once. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling NestedSampling.EvidenceBounds
namespace ParticleReview
variable {d : ℕ} (M : Model d) (s : ℝ) (R : Kernel (Point d) (Point d)) [IsMarkovKernel R]

private theorem step_bb {f : Point d → ℝ} (hf : BB f) :
    BB (refreshStep M R (r s) f) := by
  obtain ⟨C,hC⟩ := hf.bound
  exact ⟨measurable_refreshStep M R _ hf.meas,C,abs_refreshStep_le M R _ hC⟩

private theorem pair_bb {f g : Point d → ℝ} (hf : BB f) (hg : BB g) :
    BB (fun p : Point d × Point d =>
      f p.1 * (if M.mass p.2 < r s then g p.2 else g p.1)) := by
  obtain ⟨C,hC⟩ := hg.bound
  refine (hf.comp measurable_fst).mul ⟨Measurable.ite
    (measurableSet_lt (M.measurable_mass.comp measurable_snd) measurable_const)
    (hg.meas.comp measurable_snd) (hg.meas.comp measurable_fst),C,?_⟩
  intro p
  split <;> exact hC _

private theorem int_bb {A : Type*} [MeasurableSpace A] {f : A → ℝ} (hf : BB f)
    (μ : Measure A) [IsFiniteMeasure μ] : Integrable f μ :=
  .of_bound hf.meas.aestronglyMeasurable _ (ae_of_all _ hf.bound.choose_spec)

/-- Detailed balance for a single strict-cut step, including the diagonal
contribution from proposed destinations on or outside the boundary. -/
theorem scaleStep_swap (hr : R.IsReversible M.prior)
    {f g : Point d → ℝ} (hf : BB f) (hg : BB g) :
    fluidLiveMean M s (fun x => f x * refreshStep M R (r s) g x) =
    fluidLiveMean M s (fun x => g x * refreshStep M R (r s) f x) := by
  let A := {x | M.mass x < r s}
  have hA : MeasurableSet A := measurableSet_lt M.measurable_mass measurable_const
  let μ := M.prior ⊗ₘ R
  let F (p : Point d × Point d) := f p.1 * (if M.mass p.2 < r s then g p.2 else g p.1)
  let G (p : Point d × Point d) := g p.1 * (if M.mass p.2 < r s then f p.2 else f p.1)
  have hi : Integrable F μ := int_bb (pair_bb M s hf hg) μ
  have hj : Integrable G μ := int_bb (pair_bb M s hg hf) μ
  have hm : Measurable G := (pair_bb M s hg hf).meas
  have hacc : (∫ p in A ×ˢ A, F p ∂μ) = ∫ p in A ×ˢ A, G p ∂μ := by
    have he := setIntegral_map (hA.prod hA) hm.aestronglyMeasurable
      (measurable_swap.aemeasurable (μ := μ))
    have hswap : Prod.swap ⁻¹' (A ×ˢ A) = A ×ˢ A := by ext p; exact and_comm
    rw [hswap,show μ.map Prod.swap = μ from reversible_swap hr] at he
    refine Eq.trans ?_ he.symm
    apply setIntegral_congr_fun (hA.prod hA)
    intro p hp
    have hx : M.mass p.1 < r s := hp.1
    have hy : M.mass p.2 < r s := hp.2
    simp only [F,G,Prod.fst_swap,Prod.snd_swap,hx,hy,ite_true,mul_comm]
  have hrej : (∫ p in A ×ˢ Aᶜ, F p ∂μ) = ∫ p in A ×ˢ Aᶜ, G p ∂μ := by
    apply setIntegral_congr_fun (hA.prod hA.compl)
    intro p hp
    have hy : ¬ M.mass p.2 < r s := hp.2
    simp only [F,G,hy,ite_false,mul_comm]
  have hsplit : A ×ˢ (univ : Set (Point d)) = A ×ˢ A ∪ A ×ˢ Aᶜ := by
    rw [← prod_union,union_compl_self]
  have hd : Disjoint (A ×ˢ A) (A ×ˢ Aᶜ) :=
    disjoint_left.mpr fun _ hp hq => hq.2 hp.2
  have he : (∫ p in A ×ˢ univ, F p ∂μ) = ∫ p in A ×ˢ univ, G p ∂μ := by
    rw [hsplit,setIntegral_union hd (hA.prod hA.compl) hi.integrableOn hi.integrableOn,
      setIntegral_union hd (hA.prod hA.compl) hj.integrableOn hj.integrableOn,hacc,hrej]
  rw [Measure.setIntegral_compProd hA MeasurableSet.univ hi.integrableOn,
    Measure.setIntegral_compProd hA MeasurableSet.univ hj.integrableOn] at he
  rw [fluidLiveMean_eq_setIntegral,fluidLiveMean_eq_setIntegral]
  congr 1
  simpa only [A,F,G,refreshStep,Measure.restrict_univ,integral_const_mul] using he

private theorem norm_lower {f g : Point d → ℝ} (hf : BB f) (hg : BB g)
    {l : ℝ} (hl : 0 ≤ l)
    (h : l * fluidLiveMean M s (fun x => f x * f x) ≤ fluidLiveMean M s (fun x => f x * g x)) :
    l^2 * fluidLiveMean M s (fun x => f x * f x) ≤ fluidLiveMean M s (fun x => g x * g x) := by
  let μ := M.prior.restrict {x | M.mass x < r s}
  have h₁ := int_bb (hf.mul hf) μ
  have h₂ := int_bb (hf.mul hg) μ
  have h₃ := int_bb (hg.mul hg) μ
  have he : (∫ x, (2*l)*(f x*g x) - l^2*(f x*f x) ∂μ) ≤ ∫ x, g x * g x ∂μ := by
    apply integral_mono ((h₂.const_mul (2*l)).sub (h₁.const_mul (l^2))) h₃
    intro x
    simp only [Pi.sub_apply]
    nlinarith only [sq_nonneg (g x-l*f x)]
  rw [integral_sub (h₂.const_mul (2*l)) (h₁.const_mul (l^2)),integral_const_mul,
    integral_const_mul] at he
  have hp : 0 < r s := Real.exp_pos _
  rw [fluidLiveMean_eq_setIntegral,fluidLiveMean_eq_setIntegral,← mul_div_assoc,
    div_le_div_iff_of_pos_right hp] at h ⊢
  unfold μ at he
  linarith only [mul_le_mul_of_nonneg_left h hl,he]

omit [IsMarkovKernel R] in
private theorem two_steps (n : ℕ) (f : Point d → ℝ) :
    refreshProduct M (List.replicate (n+2) R) (r s) f =
      refreshStep M R (r s) (refreshProduct M (List.replicate n R) (r s)
        (refreshStep M R (r s) f)) := by
  rw [List.replicate_succ,List.replicate_add n 1]
  simp only [refreshProduct,List.foldr_cons,List.foldr_append,List.replicate_one,
    List.foldr_nil]

/-- A uniform quadratic lower bound on one censored step passes to every
integer power, including odd powers and the empty product. -/
theorem scalePower_lower (hr : R.IsReversible M.prior) {l : ℝ} (hl : 0 ≤ l)
    (h : ∀ f : Point d → ℝ, BB f →
      l * fluidLiveMean M s (fun x => f x * f x) ≤
        fluidLiveMean M s (fun x => f x * refreshStep M R (r s) f x))
    (n : ℕ) (f : Point d → ℝ) (hf : BB f) :
    l ^ n * fluidLiveMean M s (fun x => f x * f x) ≤
      fluidLiveMean M s (fun x => f x * refreshProduct M (List.replicate n R) (r s) f x) := by
  induction n using Nat.twoStepInduction generalizing f with
  | zero => simp [refreshProduct]
  | one =>
    rw [pow_one]
    exact h f hf
  | more n ih _ =>
    let g := refreshStep M R (r s) f
    have hg : BB g := step_bb M s R hf
    have hm : ∀ K ∈ List.replicate n R, IsMarkovKernel K := by
      intro K hK
      rw [(List.mem_replicate.mp hK).2]
      infer_instance
    have hb : BB (refreshProduct M (List.replicate n R) (r s) g) := by
      obtain ⟨C,hC⟩ := hg.bound
      exact ⟨measurable_refreshProduct M _ hm _ hg.meas,C,abs_refreshProduct_le M _ hm _ hC⟩
    rw [two_steps,scaleStep_swap M s R hr hf hb,pow_add,mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (norm_lower M s hf hg hl (h f hf))
      (pow_nonneg hl n)) ?_
    simpa only [mul_comm] using ih g hg

end ParticleReview
