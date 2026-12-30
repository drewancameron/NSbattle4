module

public import ParticleIntrinsicLower
public import ParticleIntrinsicInverse

/-! # A denominator bound for logarithmic deadlines

The initial score average controls the completed total up to a polynomial
factor in population. Its inverse eighth moment is bounded uniformly on
the full noise law, before any selection or stopping. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Menu.Lift

variable {q : ℕ} {E : Type*} [MeasurableSpace E]
    {ι : Type} [MeasurableSpace ι] {M : Model q} {π : Measure E} [IsProbabilityMeasure π]
    {z L : E → ℝ} {K : ι → Fin M.T → Kernel E E}

/-- The positive lower bound holds for the realised deadline index, even
when the search has not hit the threshold by the deadline. -/
theorem deadline_floor (D : Lift M π z K) (C : Selector E ι)
    (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y) (hu : π.map L = unitDraw)
    (δ : ℝ) (d n : ℕ) (hn : 16 ≤ population n) {H : ℝ}
    (hH : H ≤ (d:ℝ) * Real.log (population n)) :
    let I := fun ζ : TargetNoise M E n => (∑ j, L (ζ.1 j)) / population n
    let P := targetLaw M π n
    (∀ᵐ ζ ∂P, 0 < I ζ ∧ I ζ ≤ population n ^ d *
      D.targetTotal C n ζ (D.deadlineIndex C L δ H n ζ) L) ∧
    Integrable (fun ζ => ((I ζ)⁻¹)^8) P ∧ (∫ ζ, ((I ζ)⁻¹)^8 ∂P) ≤ Real.exp 16 := by
  intro I P
  have hfst : MeasurePreserving Prod.fst P (Measure.pi fun _ : Label n => π) :=
    measurePreserving_fst
  obtain ⟨hp,hi,hb⟩ := Intrinsic.inverse_eighth hL hu n hn
  refine ⟨?_,hfst.integrable_comp_of_integrable hi,?_⟩
  case refine_2 =>
    unfold I P targetLaw
    rw [integral_fun_fst (fun x : Label n → E => (((∑ j, L (x j)) / population n)⁻¹)^8),
      probReal_univ,one_smul]
    exact hb
  have hN : 0 < population n := by linarith
  have ha : 0 ≤ (d:ℝ) * Real.log (population n) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
  filter_upwards [hfst.quasiMeasurePreserving.ae hp] with ζ hζ
  have hl := D.deadline_lower C h0 δ ha hH n ζ
  rw [r,Real.exp_neg,Real.exp_nat_mul,Real.exp_log hN,
    inv_mul_le_iff₀ (pow_pos hN d)] at hl
  exact ⟨hζ,hl⟩

end ParticleReview.Menu.Lift
