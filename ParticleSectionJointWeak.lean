module

public import ParticleSectionResponse

/-! # Transfer of weak convergence between row spaces

Two triangular arrays on different probability spaces have the same weak
limit when the laws of their observations differ by a vanishing amount on
every measurable set. The comparison uses the closed set form of the
portmanteau theorem. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
open scoped ENNReal NNReal
namespace ParticleReview.Growing

/-- A one-sided bound on every measurable set already transfers the weak
limit. -/
theorem joint_weak_transfer_of_le {A B : ℕ → Type}
    [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSpace (B n)]
    {P : ∀ n, Measure (A n)} {Q : ∀ n, Measure (B n)}
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν]
    {U : ∀ n, A n → E} {V : ∀ n, B n → E}
    (h : TendstoInDistribution U atTop id P ν)
    (hu : ∀ n, Measurable (U n)) (hv : ∀ n, Measurable (V n))
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (he : ∀ n (s : Set E), MeasurableSet s →
      (Q n).real (V n ⁻¹' s) ≤ (P n).real (U n ⁻¹' s) + b n) :
    TendstoInDistribution V atTop id Q ν := by
  refine ⟨fun n => (hv n).aemeasurable, aemeasurable_id, ?_⟩
  refine tendsto_of_forall_isClosed_limsup_le' fun F hF => ?_
  have hP := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hF
  simp only [ProbabilityMeasure.coe_mk] at hP ⊢
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hev : ∀ᶠ n in atTop, b n < (ε : ℝ) := hb.eventually (gt_mem_nhds hε')
  have step : ∀ᶠ n in atTop,
      (Q n).map (V n) F ≤ (P n).map (U n) F + (ε : ℝ≥0∞) := by
    filter_upwards [hev] with n hn
    rw [Measure.map_apply (hv n) hF.measurableSet,
      Measure.map_apply (hu n) hF.measurableSet]
    have hr : (Q n).real (V n ⁻¹' F) ≤ (P n).real (U n ⁻¹' F) + (ε : ℝ) :=
      (he n F hF.measurableSet).trans (by linarith)
    calc (Q n) (V n ⁻¹' F)
        = ENNReal.ofReal ((Q n).real (V n ⁻¹' F)) := (ofReal_measureReal).symm
      _ ≤ ENNReal.ofReal ((P n).real (U n ⁻¹' F) + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal hr
      _ ≤ ENNReal.ofReal ((P n).real (U n ⁻¹' F)) + ENNReal.ofReal (ε : ℝ) :=
          ENNReal.ofReal_add_le
      _ = (P n) (U n ⁻¹' F) + (ε : ℝ≥0∞) := by
          rw [ofReal_measureReal, ENNReal.ofReal_coe_nnreal]
  calc limsup (fun n => (Q n).map (V n) F) atTop
      ≤ limsup (fun n => (P n).map (U n) F + (ε : ℝ≥0∞)) atTop :=
        limsup_le_limsup step
    _ = limsup (fun n => (P n).map (U n) F) atTop + (ε : ℝ≥0∞) :=
        limsup_add_const atTop _ _ (by isBoundedDefault) (by isBoundedDefault)
    _ ≤ ν.map id F + (ε : ℝ≥0∞) := by gcongr

/-- Weak convergence passes from one triangular array to another on
different row spaces when their laws differ by at most `b n` on every
measurable set and `b n` tends to zero. -/
theorem joint_weak_transfer {A B : ℕ → Type}
    [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSpace (B n)]
    {P : ∀ n, Measure (A n)} {Q : ∀ n, Measure (B n)}
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν]
    {U : ∀ n, A n → E} {V : ∀ n, B n → E}
    (h : TendstoInDistribution U atTop id P ν)
    (hu : ∀ n, Measurable (U n)) (hv : ∀ n, Measurable (V n))
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (he : ∀ n (s : Set E), MeasurableSet s →
      |(P n).real (U n ⁻¹' s) - (Q n).real (V n ⁻¹' s)| ≤ b n) :
    TendstoInDistribution V atTop id Q ν :=
  joint_weak_transfer_of_le h hu hv hb fun n s hs => by
    have := (abs_le.mp (he n s hs)).1
    linarith

end ParticleReview.Growing
