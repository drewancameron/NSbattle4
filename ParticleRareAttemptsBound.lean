module

public import ParticleRareAttempts
public import ParticleE2Volume
import Mathlib.MeasureTheory.Integral.Prod

/-! # Expected number of acceptances at a rare Gaussian cutoff

An accepted destination has rank strictly below the victim's. The uniform
Gaussian proposal estimate therefore applies after every possible partial
walk, including paths that have already moved. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.Rare
variable {d : ℕ} (M : Model d)

private theorem bounded_integrable {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {f : A → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ a, f a ∈ Icc (0:ℝ) B) : Integrable f μ :=
  .of_bound hf.aestronglyMeasurable B (ae_of_all _ fun a => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb a).1]
    exact (hb a).2)

/-- One fresh attempt from an arbitrary point, with the victim held fixed. -/
theorem flag_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 1 ≤ b → ∀ z, M.mass z ≤ r b → ∀ x,
      (∫ e, flag M z x e ∂M.proposal.prod unitDraw) ≤ C * r b := by
  obtain ⟨C,hC,h⟩ := rareProposal_bound M
  refine ⟨C,hC,fun b hb z hz x => ?_⟩
  let f (y : Point d) : ℝ := if M.mass y < r b then 1 else 0
  have hf : Measurable f :=
    Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
      measurable_const measurable_const
  have hfb (y) : f y ∈ Icc (0:ℝ) 1 := by unfold f; split <;> simp
  have hproposal := h b hb 1 zero_le_one f hf hfb
    (fun y hy => ite_eq_right hy.not_gt) x
  rw [one_mul] at hproposal
  have hflag : Measurable (flag M z x) :=
    measurable_flag M measurable_const measurable_const measurable_id
  have hi : Integrable (flag M z x) (M.proposal.prod unitDraw) :=
    bounded_integrable hflag (flag_mem M z x)
  have hfi : Integrable (fun v => f (x + v)) M.proposal :=
    bounded_integrable (hf.comp (measurable_const_add _)) (fun _ => hfb _)
  rw [integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left hfi fun v => ?_).trans hproposal
  have hu : Integrable (fun u => flag M z x (v,u)) unitDraw :=
    bounded_integrable (hflag.comp measurable_prodMk_left) (fun _ => flag_mem M _ _ _)
  have hle (u : ℝ) : flag M z x (v,u) ≤ f (x + v) := by
    unfold flag
    split
    · rename_i ha
      have hm := ((M.likelihood_lt_iff_mass_lt z (x + v)).mp ha.1).trans_le hz
      exact (ite_eq_left hm).symm.le
    · exact (hfb _).1
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono hu (integrable_const (f (x + v))) hle

/-- The bound is uniform in the seed of the remaining walk. -/
theorem attemptCount_bound (z : Point d) {a : ℝ}
    (h : ∀ x, (∫ e, flag M z x e ∂M.proposal.prod unitDraw) ≤ a) (k : ℕ) (x : Point d) :
    (∫ e, attemptCount M z k x e ∂Measure.pi (fun _ : Fin k => M.proposal.prod unitDraw))
      ≤ k * a := by
  let Q := M.proposal.prod unitDraw
  induction k generalizing x with
  | zero => simp [attemptCount]
  | succ k ih =>
    let R := Measure.pi fun _ : Fin k => Q
    let y := attempt M.toSamplerData (M.likelihood z) x
    let F := fun p : (Point d × ℝ) × (Fin k → Point d × ℝ) =>
      flag M z x p.1 + attemptCount M z k (y p.1) p.2
    have hy : Measurable y :=
      measurable_attempt M.toSamplerData measurable_const measurable_const measurable_id
    have hf : Measurable (flag M z x) :=
      measurable_flag M measurable_const measurable_const measurable_id
    have hfi : Integrable (flag M z x) Q := bounded_integrable hf (flag_mem M z x)
    have hF : Measurable F := (hf.comp measurable_fst).add
      (measurable_attemptCount M measurable_const (hy.comp measurable_fst) measurable_snd)
    have hi : Integrable F (Q.prod R) := by
      apply bounded_integrable hF (B := 1 + k)
      intro p
      exact ⟨add_nonneg (flag_mem M _ _ _).1 (attemptCount_mem M _ _ _ _).1,
        add_le_add (flag_mem M _ _ _).2 (attemptCount_mem M _ _ _ _).2⟩
    have hsplit : (∫ e, attemptCount M z (k+1) x e ∂Measure.pi (fun _ : Fin (k+1) => Q)) =
        ∫ p, F p ∂Q.prod R := by
      simpa only [F, R, y, attemptCount, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv, Equiv.coe_fn_symm_mk, Fin.removeNth_zero, Fin.tail_def] using
        (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => Q) 0).integral_comp' F
    rw [hsplit, integral_prod _ hi]
    calc
      _ ≤ ∫ e, flag M z x e + k * a ∂Q := by
        apply integral_mono hi.integral_prod_left (hfi.add (integrable_const _))
        intro e
        have ht : Integrable (attemptCount M z k (y e)) R :=
          bounded_integrable (measurable_attemptCount M measurable_const measurable_const
            measurable_id) (attemptCount_mem M _ _ _)
        change (∫ w, flag M z x e + attemptCount M z k (y e) w ∂R) ≤ flag M z x e + k * a
        rw [integral_add (integrable_const _) ht, integral_const, probReal_univ, one_smul]
        exact add_le_add le_rfl (ih (y e))
      _ ≤ _ := by
        rw [integral_add hfi (integrable_const _), integral_const, probReal_univ, one_smul,
          Nat.cast_succ, add_mul, one_mul, add_comm (↑k * a)]
        exact add_le_add (h x) le_rfl

private theorem prod_le {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : A × B → ℝ} {a : ℝ} (hi : Integrable f (μ.prod ν))
    (h : ∀ x, (∫ y, f (x,y) ∂ν) ≤ a) : (∫ p, f p ∂μ.prod ν) ≤ a := by
  rw [integral_prod _ hi]
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono hi.integral_prod_left (integrable_const a) h

/-- Uniform over the population, cloud, victim order and survivor choice. -/
theorem accepted_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 1 ≤ b → ∀ (n : ℕ) (X : Label n → Point d),
      (∀ i, M.mass (X i) ≤ r b) →
      (∫ e, accepted M X e ∂eventLaw M.toSamplerData n) ≤ C * M.T * r b := by
  obtain ⟨C,hC,h⟩ := flag_bound M
  refine ⟨C,hC,fun b hb n X hX => ?_⟩
  have hm : Measurable (accepted M X) := (measurable_accepted M n).of_uncurry_left
  have hmem (e) : accepted M X e ∈ Icc (0:ℝ) M.T :=
    ⟨accepted_nonneg M X e, accepted_le M X e⟩
  rw [eventLaw]
  apply prod_le (bounded_integrable hm hmem)
  intro o
  apply prod_le (bounded_integrable (hm.comp measurable_prodMk_left) (fun _ => hmem _))
  intro j
  let i := victim M.toSamplerData X o
  rw [mul_comm C, mul_assoc]
  exact attemptCount_bound M (X i) (h b hb _ (hX i)) M.T (X (i.succAbove j))

end ParticleReview.Rare
