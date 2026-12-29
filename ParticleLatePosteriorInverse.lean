module

public import ParticleLatePosteriorControl
import RecordDomination

/-! # Inverse moments for the completed denominator

A single initial likelihood, the first deletion, bounds the completed
denominator from below on the entire infinite stream. The sum of the
inverse fourth powers has an explicit expectation by initialization.
No bound on the distribution of the first strict hit is used. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {f : Point d → ℝ} {B : ℝ}

theorem first_likelihood_le (S : RefreshSchedule M) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) :
    M.likelihood (S.deleted n ω 1) ≤ gridTotal S M.likelihood n ω k := by
  let L := M.likelihood (S.deleted n ω 1)
  have hd (j : ℕ) : L ≤ M.likelihood (S.deleted n ω (j+1)) := by
    change M.likelihood (S.deleted n ω (0+1)) ≤ _
    rw [← not_lt,M.likelihood_lt_iff_mass_lt,S.mass_deleted_succ,S.mass_deleted_succ]
    exact (S.antitone_currentMass n ω (Nat.zero_le j)).not_gt
  have he : (∑ j ∈ Finset.range k, eventWeight n (j+1) * L) + remainingWeight n k * L = L := by
    rw [← Finset.sum_mul,sum_eventWeight]
    ring
  exact he.ge.trans (add_le_add
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hd j) (eventWeight_succ_pos n j).le)
    (mul_le_mul_of_nonneg_left (deleted_le_liveMean S n ω (Nat.zero_le k)) (Real.exp_pos _).le))

/-- The contribution outside a deterministic polynomial bound has
mean at most a constant over the population. One random variable
controls all finite events. -/
theorem posteriorVariance_excess (M : Model d)
    (hi : Integrable (fun x => (M.likelihood x)⁻¹^4) M.prior)
    (bf : ∀ x, |f x| ≤ B) (n : ℕ) :
    ∃ X : Noise M.toSamplerData n → ℝ,
      Integrable X (runLaw M.toSamplerData n) ∧ (∀ ω, 0 ≤ X ω) ∧
      (∫ ω, X ω ∂runLaw M.toSamplerData n) =
        (∫ x, (M.likelihood x)⁻¹^4 ∂M.prior) / population n ∧
      ∀ ω k, gridPosteriorVariance M f n ω k ≤ (16*B)^4 * population n ^ 6 + X ω := by
  let D := M.toSamplerData
  let S := RefreshSchedule.gaussian M
  let F := fun x => (M.likelihood x)⁻¹^4
  let X := fun ω : Noise D n => (∑ i, F (ω.1 i)) / (population n)^2
  have hp (i : Label n) := measurePreserving_initial_label D n i
  have hI (i : Label n) : Integrable (fun ω : Noise D n => F (ω.1 i)) (runLaw D n) :=
    (hp i).integrable_comp_of_integrable hi
  have hX : Integrable X (runLaw D n) :=
    (integrable_finsetSum Finset.univ fun i _ => hI i).div_const _
  have hN : 0 < population n := by unfold population; positivity
  have hF (x) : 0 ≤ F x := by unfold F; positivity
  refine ⟨X,hX,fun ω => div_nonneg (Finset.sum_nonneg fun _ _ => hF _) (sq_nonneg _),?_,?_⟩
  · have he (i : Label n) :
        (∫ ω : Noise D n, F (ω.1 i) ∂runLaw D n) = ∫ x, F x ∂D.prior := by
      have hm : Measurable F := ((PositivePayoff.likelihood M).measurable.inv.pow_const 4)
      rw [← (hp i).map_eq,integral_map (hp i).measurable.aemeasurable hm.aestronglyMeasurable]
    unfold X
    rw [integral_div,integral_finsetSum _ (fun i _ => hI i)]
    change (∑ i : Label n, (∫ ω : Noise D n, F (ω.1 i) ∂runLaw D n)) / _ =
      (∫ x, F x ∂D.prior) / _
    simp only [he,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
      show (Fintype.card (Label n) : ℝ) = population n by simp [Label,population]]
    field_simp
  intro ω k
  let z := gridTotal S M.likelihood n ω k
  have hz : 0 < z := gridTotal_likelihood_pos S n ω k
  let a := victim D ω.1 (ω.2 0).1
  have hl : M.likelihood (ω.1 a) ≤ z := first_likelihood_le S n ω k
  have hu : z⁻¹^4 / (population n)^2 ≤ X ω := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact (pow_le_pow_left₀ (inv_nonneg.mpr hz.le)
      (inv_anti₀ (M.likelihood_pos _) hl) 4).trans (Finset.single_le_sum (f := fun i => F (ω.1 i))
          (fun i _ => hF _) (Finset.mem_univ a))
  refine (gridPosteriorVariance_bound M bf n ω k).trans
    (le_trans ?_ (add_le_add_right hu _))
  change (16*B*population n)^2 * z⁻¹^2 ≤ _
  have hh := sq_nonneg ((16*B)^2 * population n ^ 4 - z⁻¹ ^ 2)
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  nlinarith only [hh,sq_nonneg (16*B*(population n)^2*z⁻¹)]

end ParticleReview.Shrinking
