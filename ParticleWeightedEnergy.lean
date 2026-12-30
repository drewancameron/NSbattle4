module

public import ParticleWeightedEnergyDef
public import ParticleWeightedBirth

/-! # One-event energy bound up to the first small cut

The cross term is controlled by the squared live sum. Birth squares
are charged twice, once in each of the two random terms of the energy.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Intrinsic
open Menu

private theorem tail_update {E : Type*} {n : ℕ} (F : E → ℝ) (d : ℝ) (X : Label n → E)
    (v : Label n) (hv : F (X v) = 0) (y : E) :
    tailEnergy F d (Function.update X v y) = tailEnergy F d X +
      2 * (∑ i, F (X i)) * F y + 2 * F y ^ 2 := by
  unfold tailEnergy
  rw [Fin.sum_univ_succAbove (fun i => F (Function.update X v y i)) v,
    Fin.sum_univ_succAbove (fun i => F (Function.update X v y i)^2) v,
    Fin.sum_univ_succAbove (fun i => F (X i)) v,
    Fin.sum_univ_succAbove (fun i => F (X i)^2) v]
  simp only [Function.update_self,Function.update_of_ne (Fin.succAbove_ne _ _),hv]
  ring

private theorem tail_arithmetic (n : ℕ) {s q b t d : ℝ} (hb : b ≤ 1) (hd : 0 ≤ d)
    (ht : t ≤ q / (n+1:ℝ) + d) :
    (s ^ 2 + q + population n * d) + 2 * s * (b * s / (n+1:ℝ)) + 2 * t ≤
      (1 + 2 / (n+1:ℝ)) * (s ^ 2 + q + population n * d) := by
  have h : 0 < (n+1:ℝ) := by positivity
  unfold population
  field_simp at ht ⊢
  nlinarith [mul_le_of_le_one_left (sq_nonneg s) hb]

private theorem tail_step_energy {E Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] {n : ℕ} (F : E → ℝ) (d : ℝ) (X : Label n → E)
    (v : Label n) (hv : F (X v) = 0) (W : Ω → E) {b : ℝ} (hb : b ≤ 1) (hd : 0 ≤ d)
    (h : Integrable (fun e => F (W e)) ρ ∧ Integrable (fun e => F (W e) ^ 2) ρ ∧
      (∫ e, F (W e) ∂ρ) = b * (∑ i, F (X i)) / (n+1:ℝ) ∧
      (∫ e, F (W e) ^ 2 ∂ρ) ≤ (∑ i, F (X i)^2)/(n+1:ℝ) + d) :
    let G := fun e => tailEnergy F d (Function.update X v (W e))
    Integrable G ρ ∧ (∫ e, G e ∂ρ) ≤ (1 + 2 / (n+1:ℝ)) * tailEnergy F d X := by
  intro G
  have he : G = fun e => tailEnergy F d X + 2 * (∑ i, F (X i)) * F (W e) +
      2 * F (W e) ^ 2 := funext fun e => tail_update F d X v hv (W e)
  have h1 := h.1.const_mul (2 * ∑ i, F (X i))
  have h2 := h.2.1.const_mul 2
  have h3 := integrable_const (μ := ρ) (tailEnergy F d X)
  rw [he]
  refine ⟨(h3.add h1).add h2,?_⟩
  have h4 : Integrable (fun e => tailEnergy F d X + 2 * (∑ i, F (X i)) * F (W e)) ρ := h3.add h1
  rw [integral_add h4 h2,integral_add h3 h1,integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_const_mul,h.2.2.1]
  exact tail_arithmetic n hb hd h.2.2.2

/-- Uniform over every selector frozen before drawing the surviving label. -/
theorem weighted_energy {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {m n : ℕ} {hm : 0 < m} (D : Run ν down hm) (C : Selector (ℝ × Y) Mix.Weight)
    {f : ℝ → ℝ} {g : Y → ℝ} {c : ℝ}
    (hf : Measurable f) (hi : Integrable f radial) (h0 : (∫ t, f t ∂radial) = 0)
    (h2 : Integrable (fun t => f t ^ 2) radial)
    (hs : ∀ t, c ≤ tailRank t → f t = 0) (hg : Measurable g) (bg : ∀ y, |g y| ≤ 1)
    (k : ℕ) (X : Label n → ℝ × Y) (o : OrderCode n)
    (ha : c ≤ down (X (victimRank down X o))) :
    let F := fun x : ℝ × Y => f x.1 * g x.2
    let d := (m : ℝ) * (∫ t, f t ^ 2 ∂radial)
    let G := fun e => tailEnergy F d (Function.update X (victimRank down X o)
      (D.mixed.targetEventBirth C k X (o,e)))
    Integrable G (birthInputs hm n) ∧
      (∫ e, G e ∂birthInputs hm n) ≤ (1 + 2 / (n+1:ℝ)) * tailEnergy F d X := by
  intro F d G
  let v := victimRank down X o
  have hv : F (X v) = 0 := by unfold F; rw [hs _ ha,zero_mul]
  have hb : (1 - down (X v))^m ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr (down_mem _).2) (sub_le_self _ (down_mem _).1.le)
  have hd : 0 ≤ d := mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  exact tail_step_energy (birthInputs hm n) F d X v hv
    (fun e => D.mixed.targetEventBirth C k X (o,e)) hb hd
    (weighted_birth D C hf hi h0 h2 hs hg bg k X o ha)

end ParticleReview.Intrinsic
