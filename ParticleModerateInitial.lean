module

public import ParticleModerateStep
import Mathlib.MeasureTheory.Integral.Pi

/-! # The initial part of the compensated exponential -/

@[expose] public section
noncomputable section
open MeasureTheory Real NestedSampling
namespace ParticleReview.Moderate

variable {d : ℕ} (D : SamplerData d) {u B ε : ℝ} {g : Point d → ℝ}

def priorCov (g : Point d → ℝ) := testCov (fun f => ∫ x, f x ∂D.prior) g g

def priorZ (g : Point d → ℝ) (x : Point d) := g x - ∫ y, g y ∂D.prior

theorem priorZ_le (bg : ∀ x, |g x| ≤ B) (x) : |priorZ D g x| ≤ 2*B := by
  have hπ : |∫ y, g y ∂D.prior| ≤ B := by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := D.prior)
      (f := g) (ae_of_all _ bg)
  exact (abs_sub _ _).trans (by linarith [bg x])

theorem prior_step (ht : Sandwich B ε u) (hg : Measurable g) {C : ℝ} (bg : ∀ x, |g x| ≤ C)
    (hb : 2*C ≤ B) (hv : |priorCov D g| ≤ B) :
    let A := ∫ x, exp (u * priorZ D g x - u^2/2 * priorCov D g) ∂D.prior
    exp (-ε*u^2) ≤ A ∧ A ≤ exp (ε*u^2) := by
  let m := ∫ x, g x ∂D.prior
  have hi : Integrable g D.prior := .of_bound hg.aestronglyMeasurable C (ae_of_all _ bg)
  have h0 : (∫ x, 1 * priorZ D g x ∂D.prior) = 0 := by
    simp [priorZ, integral_sub hi (integrable_const _)]
  have h2 : (∫ x, 1 * (priorZ D g x * priorZ D g x) ∂D.prior) =
      ∫ _ : Point d, 1 * priorCov D g ∂D.prior := by
    have hi2 := hi.mul_bdd hg.aestronglyMeasurable (ae_of_all _ bg)
    have he (x) : 1 * (priorZ D g x * priorZ D g x) = g x*g x - 2*m*g x + m*m := by
      unfold priorZ m
      ring
    simp_rw [he]
    rw [integral_add (by exact hi2.sub (hi.const_mul (2*m))) (integrable_const _),
      integral_sub hi2 (hi.const_mul _), integral_const_mul]
    simp [priorCov,testCov,m]
    ring
  simpa using (weighted_step ht (integrable_const (μ := D.prior) 1) (fun _ => zero_le_one)
    (show Measurable (priorZ D g) from hg.sub measurable_const)
    (measurable_const (a := priorCov D g)) (fun x => (priorZ_le D bg x).trans hb)
    (fun _ => hv) h0 h2).2

def startTilt (n : ℕ) (g : Point d → ℝ) (u : ℝ) (ω : Noise D n) :=
  exp (∑ i : Label n, (u * priorZ D g (ω.1 i) - u^2/2 * priorCov D g))

theorem initial_tilt (n : ℕ) (ht : Sandwich B ε u) (hg : Measurable g)
    {C : ℝ} (bg : ∀ x, |g x| ≤ C) (hb : 2*C ≤ B) (hv : |priorCov D g| ≤ B) :
    let μ := runLaw D n
    let A := ∫ ω, startTilt D n g u ω ∂μ
    Integrable (startTilt D n g u) μ ∧
    exp (population n * (-ε*u^2)) ≤ A ∧ A ≤ exp (population n * (ε*u^2)) := by
  let Z := fun x => exp (u * priorZ D g x - u^2/2 * priorCov D g)
  have he : (∫ ω, startTilt D n g u ω ∂runLaw D n) = (∫ x, Z x ∂D.prior)^(n+2) := by
    simp only [startTilt,Real.exp_sum,runLaw]
    rw [integral_fun_fst (fun X : Label n → Point d => ∏ i, Z (X i))]
    simpa [Label] using (integral_fintype_prod_eq_pow (ι := Label n) (μ := D.prior) Z)
  obtain ⟨hl,hr⟩ := prior_step D ht hg bg hb hv
  have hp : 0 < ∫ x, Z x ∂D.prior := (exp_pos _).trans_le hl
  refine ⟨?_,?_⟩
  · by_contra h
    rw [integral_undef h] at he
    exact (pow_pos hp (n+2)).ne he
  · rw [he,show population n = ((n+2:ℕ):ℝ) by simp [population], exp_nat_mul,exp_nat_mul]
    exact ⟨pow_le_pow_left₀ (exp_pos _).le hl _, pow_le_pow_left₀ hp.le hr _⟩

end ParticleReview.Moderate
