module

public import ParticleWeightedMax
public import ParticleIntrinsicReentry

/-! # Transfer a conditional energy estimate to the native labelled history

The conditional estimate may depend on the full current cloud and use the
fresh order. The estimate is averaged before applying the exit inequality.
The input blocks contain the uniform survivor slot and all attempts. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Intrinsic
open Menu

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {m n : ℕ} {hm : 0 < m} (D : Run ν down hm) (C : Selector (ℝ × Y) Mix.Weight)

def aboveFloor (c : ℝ) (X : Label n → ℝ × Y) : Prop :=
  ∀ o : OrderCode n, c ≤ down (X (victimRank down X o))

include D C in
omit [IsProbabilityMeasure ν] in
private theorem measurable_floor (c : ℝ) :
    MeasurableSet {X : Label n → ℝ × Y | aboveFloor c X} := by
  simp only [aboveFloor, ofPred_forall]
  refine MeasurableSet.iInter fun o => measurableSet_le measurable_const (measurable_down.comp ?_)
  have := D.mixedJoint
  have hv : Measurable (fun X : Label n → ℝ × Y => victimRank down X o) :=
    D.mixed.measurable_targetVictim C 0 measurable_id measurable_const
  exact (measurable_from_prod_countable_left (f := fun p : (Label n → ℝ × Y) × Label n =>
    p.1 p.2) measurable_pi_apply).comp (measurable_id.prodMk hv)

theorem history_max {E : (Label n → ℝ × Y) → ℝ} (he : Measurable E) (h0 : ∀ X, 0 ≤ E X)
    (hi : Integrable E (Measure.pi fun _ : Label n => prior ν))
    {q c : ℝ} (hq : 1 ≤ q)
    (hb : ∀ (k : ℕ) (X : Label n → ℝ × Y) (o : OrderCode n), c ≤ down (X (victimRank down X o)) →
      let V := fun e => E (Function.update X (victimRank down X o)
        (D.mixed.targetEventBirth C k X (o,e)))
      Integrable V (birthInputs hm n) ∧ (∫ e, V e ∂birthInputs hm n) ≤ q * E X)
    {T : ℝ} (ht : 0 < T) (l : ℕ) :
    (targetLaw (Plateau.witness m hm) (prior ν) n).real {ζ | ∃ k ≤ l,
      (∀ j < k, aboveFloor c (D.mixed.targetLive C n ζ j)) ∧
        T ≤ E (D.mixed.targetLive C n ζ k)} * T ≤
      q^l * (∫ X, E X ∂Measure.pi fun _ : Label n => prior ν) := by
  have := D.mixedJoint
  let M := (Plateau.witness m hm).toSamplerData
  let F (k : ℕ) (p : (Label n → ℝ × Y) × EventNoise M n) :=
    Function.update p.1 (victimRank down p.1 p.2.1) (D.mixed.targetEventBirth C k p.1 p.2)
  have hf (k) : Measurable (F k) := by
    apply Measurable.of_eval
    intro i
    simp only [F, Function.update_apply]
    exact Measurable.ite (measurableSet_eq_fun measurable_const
      (D.mixed.measurable_targetVictim C k measurable_fst measurable_snd.fst))
      (D.mixed.measurable_targetEventBirth C k measurable_fst measurable_snd) measurable_fst.eval
  refine energy_max _ (eventLaw M n) he h0 hi hq F hf (measurable_floor D C c) ?_
    (D.mixed.targetLive C n) (fun _ => rfl) (fun _ _ => rfl) ht l
  intro k X hx
  let V (b : OrderCode n × Fin (n+1) × (Fin m → Point 2 × ℝ)) := E (F k (X,b))
  have hv : Measurable V := he.comp ((hf k).comp measurable_prodMk_left)
  have : IsProbabilityMeasure (birthInputs hm n) := by unfold birthInputs; infer_instance
  have hi' : Integrable V ((uniformFinite (OrderCode n)).prod (birthInputs hm n)) :=
    (integrable_prod_iff hv.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun o => (hb k X o (hx o)).1, .of_finite⟩
  refine ⟨hi',?_⟩
  change (∫ b, V b ∂(uniformFinite (OrderCode n)).prod (birthInputs hm n)) ≤ _
  rw [integral_prod _ hi']
  exact (integral_mono hi'.integral_prod_left (integrable_const _) (fun o =>
    (hb k X o (hx o)).2)).trans_eq (by rw [integral_const,probReal_univ,one_smul])

end ParticleReview.Intrinsic
