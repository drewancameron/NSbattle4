module

public import BirthMartingale
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic

/-! # Initial covariance and orthogonality to the centred births -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace NestedSampling
variable {d : ℕ}

/-- The two initial empirical means have exactly the prior covariance divided by N. -/
theorem covariance_initial_liveMean (D : SamplerData d) (n : ℕ) {f g : Point d → ℝ}
    (hf : MemLp f 2 D.prior) (hg : MemLp g 2 D.prior) :
    covariance (fun ω => liveMean D n ω 0 f) (fun ω => liveMean D n ω 0 g) (runLaw D n) =
      covariance f g D.prior / population n := by
  let μ := Measure.pi fun _ : Label n => D.prior
  have hrow : HasLaw (fun ω : Noise D n => ω.1) μ (runLaw D n) := measurePreserving_fst.hasLaw
  have he (i : Label n) : HasLaw (Function.eval i) D.prior μ := (measurePreserving_eval (fun _ : Label n => D.prior) i).hasLaw
  have hi : iIndepFun (fun (i : Label n) (x : Label n → Point d) => x i) μ :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  let F (i : Label n) (x : Label n → Point d) := f (x i)
  let G (i : Label n) (x : Label n → Point d) := g (x i)
  have hF (i : Label n) : MemLp (F i) 2 μ := (he i).memLp_comp hf
  have hG (i : Label n) : MemLp (G i) 2 μ := (he i).memLp_comp hg
  have hoff (i j : Label n) (hij : i ≠ j) : covariance (F i) (G j) μ = 0 := by
    have ind := (hi.indepFun hij).comp₀ (φ := f) (ψ := g) (he i).aemeasurable (he j).aemeasurable
      ((he i).map_eq ▸ hf.aestronglyMeasurable.aemeasurable) ((he j).map_eq ▸ hg.aestronglyMeasurable.aemeasurable)
    exact ind.covariance_eq_zero (hF i) (hG j)
  have hdiag (i : Label n) : covariance (F i) (G i) μ = covariance f g D.prior :=
    (he i).covariance_fun_comp hf.aestronglyMeasurable.aemeasurable hg.aestronglyMeasurable.aemeasurable
  have hsum (i : Label n) : (∑ j, covariance (F i) (G j) μ) = covariance f g D.prior := by
    rw [Finset.sum_eq_single i (fun j _ h => hoff i j h.symm) (by simp), hdiag]
  let avg (h : Point d → ℝ) (x : Label n → Point d) := (∑ i, h (x i)) / population n
  change covariance (fun ω : Noise D n => avg f ω.1) (fun ω => avg g ω.1) (runLaw D n) = _
  rw [hrow.covariance_fun_comp]
  · simp only [avg, div_eq_mul_inv, covariance_mul_const_left, covariance_mul_const_right]
    rw [covariance_fun_sum_fun_sum hF hG]
    simp [hsum, Label, nsmul_eq_mul, population, mul_assoc]
    field_simp
  · simpa only [avg, F, Finset.sum_apply] using
      ((Finset.aemeasurable_sum Finset.univ fun i _ => (hF i).aestronglyMeasurable.aemeasurable).div_const (population n))
  · simpa only [avg, G, Finset.sum_apply] using
      ((Finset.aemeasurable_sum Finset.univ fun i _ => (hG i).aestronglyMeasurable.aemeasurable).div_const (population n))

/-- Every bounded initial-cloud statistic is orthogonal to the birth
innovation at event k+1 under that same row's law. -/
theorem integral_initial_mul_birthInnovation (D : SamplerData d) (n k : ℕ)
    {h : (Label n → Point d) → ℝ} (hh : Measurable h) {C : ℝ} (hb : ∀ x, |h x| ≤ C)
    {f : Point d → ℝ} (hf : Measurable f) (hbf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    (∫ ω, h ω.1 * birthInnovation D n k f ω ∂runLaw D n) = 0 := by
  obtain ⟨_, hpay, hpred, hmean⟩ := borelBirthLaw D n k f hf hbf
  change Integrable (fun ω => survivorBirthMean D (live D n ω k) (ω.2 k).1 f) (runLaw D n) at hpred
  have hinit : AEStronglyMeasurable (fun ω : Noise D n => h ω.1) (runLaw D n) :=
    (hh.comp measurable_fst).aestronglyMeasurable
  have hbound := ae_of_all (runLaw D n) (fun ω => hb ω.1)
  simp only [birthInnovation, mul_sub]
  rw [integral_sub (hpay.bdd_mul hinit hbound) (hpred.bdd_mul hinit hbound)]
  exact sub_eq_zero.mpr (hmean (fun history => h history.1) (hh.comp measurable_fst)
    ⟨C, fun history => hb history.1⟩)

end NestedSampling
