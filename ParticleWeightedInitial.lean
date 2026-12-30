module

public import ParticleMenuNative

/-! # Energy of a centred square-integrable initial cloud

For an iid cloud and a centred square-integrable mark, the squared sum
and the sum of squares each have mean equal to the population times the
second moment. No bound on the mark is used. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Intrinsic

theorem initial_energy {E : Type*} [MeasurableSpace E] {π : Measure E}
    [IsProbabilityMeasure π] {F : E → ℝ} (hf : Measurable F) (hi : Integrable F π)
    (h0 : (∫ x, F x ∂π) = 0) (h2 : Integrable (fun x => F x ^ 2) π) (n : ℕ) :
    let P := Measure.pi fun _ : Label n => π
    let G := fun X : Label n → E => (∑ i, F (X i))^2 + ∑ i, F (X i)^2
    Integrable G P ∧ (∫ X, G X ∂P) = 2 * population n * (∫ x, F x ^ 2 ∂π) := by
  intro P G
  have hF : MemLp F 2 π := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr h2
  have hlaw (i : Label n) : HasLaw (fun X : Label n → E => X i) π P :=
    (measurePreserving_eval (fun _ : Label n => π) i).hasLaw
  let Y (i : Label n) (X : Label n → E) : ℝ := F (X i)
  have hY (i : Label n) : MemLp (Y i) 2 P := (hlaw i).memLp_comp hF
  have hmean (i : Label n) : (∫ X, Y i X ∂P) = 0 :=
    ((hlaw i).integral_comp hF.aestronglyMeasurable).trans h0
  have hsq (i : Label n) : (∫ X, Y i X ^ 2 ∂P) = ∫ x, F x ^ 2 ∂π :=
    (hlaw i).integral_comp h2.aestronglyMeasurable
  have hind : iIndepFun Y P :=
    iIndepFun_pi (X := fun _ : Label n => F) fun _ => hf.aemeasurable
  have hS : MemLp (∑ i, Y i) 2 P := memLp_finsetSum' _ fun i _ => hY i
  have hvar : variance (∑ i, Y i) P = ∑ i : Label n, variance (Y i) P :=
    IndepFun.variance_sum (fun i _ => hY i) fun i _ j _ hij => hind.indepFun hij
  have hsum0 : (∫ X, (∑ i, Y i) X ∂P) = 0 := by
    simp only [Finset.sum_apply]
    have hYi (i : Label n) : Integrable (Y i) P := (hlaw i).integrable_comp hi
    rw [integral_finsetSum _ fun i _ => hYi i]
    exact Finset.sum_eq_zero fun i _ => hmean i
  have hone (i : Label n) : variance (Y i) P = ∫ x, F x ^ 2 ∂π := by
    rw [variance_eq_sub (hY i), hmean i]
    simpa using hsq i
  have hfirst : (∫ X, (∑ i, Y i X) ^ 2 ∂P) = population n * ∫ x, F x ^ 2 ∂π := by
    have h := hvar
    rw [variance_eq_sub hS, hsum0] at h
    simp only [Pi.pow_apply, Finset.sum_apply, hone, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h
    have hc : ((n + 2 : ℕ) : ℝ) = population n := by simp [population]
    rw [← hc]
    simpa using h
  have hsecond : (∫ X, ∑ i, Y i X ^ 2 ∂P) = population n * ∫ x, F x ^ 2 ∂π := by
    rw [integral_finsetSum _ fun i _ => (hY i).integrable_sq]
    simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp [population]
  have hI1 : Integrable (fun X : Label n → E => (∑ i, Y i X) ^ 2) P := by
    simpa [Finset.sum_apply] using hS.integrable_sq
  have hI2 : Integrable (fun X : Label n → E => ∑ i, Y i X ^ 2) P :=
    integrable_finsetSum _ fun i _ => (hY i).integrable_sq
  refine ⟨hI1.add hI2, ?_⟩
  change (∫ X, ((∑ i, Y i X) ^ 2 + ∑ i, Y i X ^ 2) ∂P) = _
  rw [integral_add hI1 hI2, hfirst, hsecond]
  ring

end ParticleReview.Intrinsic
