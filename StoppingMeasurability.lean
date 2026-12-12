module

public import ConditionalBirth
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

/-! # Measurability of the first strict hit and the reported evidence -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace NestedSampling
variable {d : ℕ}

theorem measurable_liveMean (D : SamplerData d) (n k : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) : Measurable (fun ω => liveMean D n ω k f) := by
  unfold liveMean
  exact (Finset.measurable_sum _ fun i _ => hf.comp (measurable_live D n k).eval).div_const _

theorem measurable_deadSum (D : SamplerData d) (n k : ℕ) :
    Measurable (fun ω => deadSum D n ω k) := by
  unfold deadSum
  exact Finset.measurable_sum _ fun i _ =>
    (D.likelihood_measurable.comp (measurable_deleted D n (i+1))).const_mul _

theorem measurable_liveRemainder (D : SamplerData d) (n k : ℕ) :
    Measurable (fun ω => liveRemainder D n ω k) :=
  (measurable_liveMean D n k D.likelihood_measurable).const_mul _

theorem measurable_total (D : SamplerData d) (n k : ℕ) : Measurable (fun ω => total D n ω k) :=
  (measurable_deadSum D n k).add (measurable_liveRemainder D n k)

private theorem measurableSet_hit (D : SamplerData d) (n k : ℕ) (δ : ℝ) :
    MeasurableSet {ω | 1 ≤ k ∧ liveRemainder D n ω k < δ * deadSum D n ω k} :=
  (MeasurableSet.const _).inter
    (measurableSet_lt (measurable_liveRemainder D n k) ((measurable_deadSum D n k).const_mul δ))

theorem measurableSet_stopExists (D : SamplerData d) (n : ℕ) (δ : ℝ) :
    MeasurableSet {ω | stopExists D n ω δ} := by
  simp only [stopExists, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun k => measurableSet_hit D n k δ

/-- The Borel space on `WithTop ℕ` represents the optional time, with `none` at infinity. -/
theorem measurable_stopTime (D : SamplerData d) (n : ℕ) (δ : ℝ) :
    Measurable (β := WithTop ℕ) (fun ω => stopTime D n ω δ) := by
  classical
  let S := {ω | stopExists D n ω δ}
  have hfind : Measurable (fun ω : S => Nat.find ω.2) := by
    apply measurable_find
    exact fun k => measurable_subtype_coe (measurableSet_hit D n k δ)
  exact Measurable.dite hfind.withTop_coe measurable_const (measurableSet_stopExists D n δ)

theorem measurable_stopIndex (D : SamplerData d) (n : ℕ) (δ : ℝ) :
    Measurable (fun ω => stopIndex D n ω δ) := by
  have h (ω : Noise D n) : stopIndex D n ω δ = WithTop.untopD 0 (stopTime D n ω δ) := by
    unfold stopIndex
    cases stopTime D n ω δ <;> rfl
  rw [funext h]
  exact (measurable_stopTime D n δ).untopD 0

private theorem measurable_total_stopIndex (D : SamplerData d) (n : ℕ) (δ : ℝ) :
    Measurable (fun ω => total D n ω (stopIndex D n ω δ)) :=
  (measurable_from_prod_countable_left (f := fun p : Noise D n × ℕ => total D n p.1 p.2)
    (measurable_total D n)).comp (measurable_id.prodMk (measurable_stopIndex D n δ))

/-- An empty hitting set returns `none`. The Borel space on `WithTop ℝ` makes that outcome
and the real-valued output on a hit jointly measurable. -/
theorem measurable_reportedEvidence (D : SamplerData d) (n : ℕ) (δ : ℝ) :
    Measurable (β := WithTop ℝ) (fun ω => reportedEvidence D n ω δ) := by
  classical
  have heq (ω : Noise D n) : reportedEvidence D n ω δ =
      (if stopExists D n ω δ then some (total D n ω (stopIndex D n ω δ)) else none) := by
    by_cases h : stopExists D n ω δ
    · simp [h, reportedEvidence_of_hit D n ω δ h]
    · simp [reportedEvidence, stopTime, h]
  rw [funext heq]
  exact Measurable.ite (measurableSet_stopExists D n δ)
    (measurable_total_stopIndex D n δ).withTop_coe (measurable_const (a := (⊤ : WithTop ℝ)))

theorem measurable_stoppedTotal (M : Model d) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    Measurable (stoppedTotal M hδ n) := by
  convert measurable_total_stopIndex M.toSamplerData n δ using 1
  funext ω
  simp [stoppedTotal, stopIndex, stopTime, stopExists_of_pos M n ω hδ]

end NestedSampling
