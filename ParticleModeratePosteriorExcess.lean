module

public import ParticleLatePosteriorFitMean
import RecordDomination

/-! # Exceptional moments of the observed posterior fit

A polynomial threshold on the reciprocal completed evidence leaves
one inverse likelihood power for controlling the excess. At moment
order p this uses a prior inverse likelihood moment of order 2p+1.
The bound holds simultaneously for all finite report indices.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {p : ℕ} {f : Point d → ℝ} {B : ℝ}

private theorem initial_power (M : Model d) (p : ℕ)
    (hi : Integrable (fun x => (M.likelihood x)⁻¹^(2*p+1)) M.prior) (n : ℕ) :
    ∃ X : Noise M.toSamplerData n → ℝ,
      Integrable X (runLaw M.toSamplerData n) ∧ (∀ ω, 0 ≤ X ω) ∧
      (∫ ω, X ω ∂runLaw M.toSamplerData n) =
        (∫ x, (M.likelihood x)⁻¹^(2*p+1) ∂M.prior) / population n ∧
      ∀ ω k, (gridTotal (.gaussian M) M.likelihood n ω k)⁻¹^(2*p+1) / (population n)^2 ≤ X ω := by
  let D := M.toSamplerData
  let S := RefreshSchedule.gaussian M
  let F := fun x => (M.likelihood x)⁻¹^(2*p+1)
  let X := fun ω : Noise D n => (∑ i, F (ω.1 i)) / (population n)^2
  have hp (i : Label n) := measurePreserving_initial_label D n i
  have hI (i : Label n) : Integrable (fun ω : Noise D n => F (ω.1 i)) (runLaw D n) :=
    (hp i).integrable_comp_of_integrable hi
  have hX : Integrable X (runLaw D n) :=
    (integrable_finsetSum Finset.univ fun i _ => hI i).div_const _
  have hN : 0 < population n := by unfold population; positivity
  have hF (x) : 0 ≤ F x := pow_nonneg (inv_nonneg.mpr (M.likelihood_pos _).le) _
  refine ⟨X,hX,fun ω => div_nonneg (Finset.sum_nonneg fun _ _ => hF _) (sq_nonneg _),?_,?_⟩
  · have he (i : Label n) :
        (∫ ω : Noise D n, F (ω.1 i) ∂runLaw D n) = ∫ x, F x ∂D.prior := by
      have hm : Measurable F := ((PositivePayoff.likelihood M).measurable.inv.pow_const _)
      rw [← (hp i).map_eq, integral_map (hp i).measurable.aemeasurable hm.aestronglyMeasurable]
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
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (pow_le_pow_left₀ (inv_nonneg.mpr hz.le)
    (inv_anti₀ (M.likelihood_pos _) hl) (2*p+1)).trans (Finset.single_le_sum (f := fun i => F (ω.1 i))
      (fun i _ => hF _) (Finset.mem_univ a))

private theorem power_excess_bound {N x : ℝ} (hn : 0 < N) (hx : 0 ≤ x) (q : ℕ) :
    N^q*x^q ≤ N^(q+(q+2)*q) + x^(q+1)/N^2 := by
  by_cases h : x ≤ N^(q+2)
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h q) (pow_nonneg hn.le _)).trans
      (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [pow_add N q ((q+2)*q),pow_mul]
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [le_div_iff₀ (by positivity),mul_right_comm,pow_succ x q,mul_comm (x^q),← pow_add]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (by positivity)

theorem posterior_power_excess (M : Model d)
    (hi : Integrable (fun x => (M.likelihood x)⁻¹^(2*p+1)) M.prior)
    (bf : ∀ x, |f x| ≤ B) :
    ∃ (r : ℕ) (C L : ℝ), 0 ≤ C ∧ ∀ n, ∃ X : Noise M.toSamplerData n → ℝ,
      Integrable X (runLaw M.toSamplerData n) ∧ (∀ ω, 0 ≤ X ω) ∧
      (∫ ω, X ω ∂runLaw M.toSamplerData n) ≤ L / population n ∧
      ∀ ω k, gridPosteriorVariance M f n ω k ^ p ≤ C * population n ^ r + X ω := by
  let C := (16*B)^(2*p)
  have hB := (abs_nonneg _).trans (bf 0)
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨2*p+(2*p+2)*(2*p),C,C*(∫ x, (M.likelihood x)⁻¹^(2*p+1) ∂M.prior),hc,?_⟩
  intro n
  obtain ⟨X,hx,hn,he,hu⟩ := initial_power M p hi n
  refine ⟨fun ω => C*X ω,hx.const_mul _,fun ω => mul_nonneg hc (hn ω),?_,?_⟩
  · rw [integral_const_mul,he,mul_div_assoc]
  intro ω k
  let z := gridTotal (.gaussian M) M.likelihood n ω k
  have hN : 0 < population n := by unfold population; positivity
  have hz : 0 < z := gridTotal_likelihood_pos (.gaussian M) n ω k
  apply (pow_le_pow_left₀ (gridPosteriorVariance_nonneg ..)
    (gridPosteriorVariance_bound M bf n ω k) p).trans
  rw [mul_pow,← pow_mul,← pow_mul,mul_pow,mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left ((power_excess_bound hN (inv_nonneg.mpr hz.le) (2*p)).trans
    (add_le_add le_rfl (hu ω k))) hc

end ParticleReview.Shrinking
