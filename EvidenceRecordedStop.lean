module

public import EvidenceStudentization

/-! # From a recorded-prefix variance estimate to the strictly stopped pivot -/

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory Filter
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ}

/-- A position record through event k. The event pairs are the deleted point
and its replacement, in chronological order. The last cloud includes replacement k.
The prefix records positions at completed events and omits the internal MH history. -/
abbrev EvidencePrefix (d n k : ℕ) :=
  (Label n → Point d) × (Fin k → Point d × Point d) × (Label n → Point d)

def recordedEvidencePrefix (D : SamplerData d) (n k : ℕ) (ω : Noise D n) : EvidencePrefix d n k :=
  (ω.1, fun i => (deleted D n ω (i.val+1), birth D n ω (i.val+1)), live D n ω k)

theorem measurable_recordedEvidencePrefix (D : SamplerData d) (n k : ℕ) :
    Measurable (recordedEvidencePrefix D n k) := by
  have h : Measurable (fun ω : Noise D n => fun i : Fin k =>
      (deleted D n ω (i.val+1), birth D n ω (i.val+1))) :=
    Measurable.of_eval fun i => (measurable_deleted D n (i.val+1)).prodMk (measurable_birth D n (i.val+1))
  convert (measurable_fst (β := ℕ → EventNoise D n)).prodMk (h.prodMk (measurable_live D n k)) using 1
  rfl

/-- Evaluate an estimator that reads only the recorded prefix available at the hit. -/
def recordedStopVariance (D : SamplerData d) (δ : ℝ)
    (V : (n k : ℕ) → EvidencePrefix d n k → ℝ) (n : ℕ) (ω : Noise D n) : ℝ :=
  let k := stopIndex D n ω δ
  V n k (recordedEvidencePrefix D n k ω)

theorem measurable_recordedStopVariance (D : SamplerData d) (δ : ℝ)
    {V : (n k : ℕ) → EvidencePrefix d n k → ℝ} (hV : ∀ n k, Measurable (V n k)) (n : ℕ) :
    Measurable (recordedStopVariance D δ V n) := by
  have h := measurable_from_prod_countable_left
    (f := fun p : Noise D n × ℕ => V n p.2 (recordedEvidencePrefix D n p.2 p.1))
    (fun k => (hV n k).comp (measurable_recordedEvidencePrefix D n k))
  exact h.comp (measurable_id.prodMk (measurable_stopIndex D n δ))

/-- A local uniform consistency criterion for a proposed within-run estimator.
The window may depend on the error tolerance. It covers only event indices
near the deterministic crossing and uses the physical row measure throughout. -/
def RecordedVarianceLocallyConsistent (D : SamplerData d) (t v : ℝ)
    (V : (n k : ℕ) → EvidencePrefix d n k → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ Tendsto (fun n => runLaw D n
    {ω | ∃ k : ℕ, |(k : ℝ)/population n-t| < η ∧
      ε ≤ |V n k (recordedEvidencePrefix D n k ω)-v|}) atTop (𝓝 0)

/-- Local uniform estimation of the variance at each event time suffices if
the deterministic variance curve is continuous at the crossing. -/
theorem recordedVarianceLocallyConsistent_of_curve (D : SamplerData d) {t : ℝ}
    {v : ℝ → ℝ} (hv : ContinuousAt v t)
    {V : (n k : ℕ) → EvidencePrefix d n k → ℝ}
    (hfit : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ Tendsto (fun n => runLaw D n
      {ω | ∃ k : ℕ, |(k : ℝ)/population n-t| < η ∧
        ε ≤ |V n k (recordedEvidencePrefix D n k ω)-v ((k : ℝ)/population n)|}) atTop (𝓝 0)) :
    RecordedVarianceLocallyConsistent D t (v t) V := by
  intro ε hε
  obtain ⟨η,hη,hrow⟩ := hfit (ε/2) (half_pos hε)
  obtain ⟨δ,hδ,hcurve⟩ := Metric.continuousAt_iff.mp hv (ε/2) (half_pos hε)
  refine ⟨min η δ, lt_min hη hδ, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrow (fun _ => bot_le)
  intro n
  apply measure_mono
  rintro ω ⟨k,hk,herr⟩
  refine ⟨k,lt_of_lt_of_le hk (min_le_left _ _), ?_⟩
  have hnear := lt_of_lt_of_le hk (min_le_right _ _)
  rw [← Real.dist_eq] at hnear
  have hdet := hcurve hnear
  rw [Real.dist_eq] at hdet
  have htri := abs_sub_le (V n k (recordedEvidencePrefix D n k ω))
    (v ((k : ℝ)/population n)) (v t)
  linarith

theorem recordedStopVariance_consistent_of_local (D : SamplerData d) {δ t v : ℝ}
    {V : (n k : ℕ) → EvidencePrefix d n k → ℝ}
    (hloc : RecordedVarianceLocallyConsistent D t v V)
    (hstop : ∀ η : ℝ, 0 < η → Tendsto (fun n => runLaw D n
      {ω | η ≤ |(stopIndex D n ω δ : ℝ)/population n-t|}) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw D n {ω | ε ≤ |recordedStopVariance D δ V n ω-v|}) atTop (𝓝 0) := by
  obtain ⟨η,hη,hfit⟩ := hloc ε hε
  have h := (hstop η hη).add hfit
  rw [zero_add] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
  intro n
  apply (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  by_cases hnear : |(stopIndex D n ω δ : ℝ)/population n-t| < η
  · exact Or.inr ⟨_,hnear,hω⟩
  · exact Or.inl (le_of_not_gt hnear)

/-- The strict-stop evidence pivot for any measurable prefix function satisfying
the local criterion. A concrete plug-in must also evaluate that function using
the recorded data and available model evaluations. Measurability permits
population constants and by itself gives no implementation. -/
theorem stoppedEvidence_recorded_pivot_of_local (M : Model d) (F : Tests M m l)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t)
    {V : (n k : ℕ) → EvidencePrefix d n k → ℝ} (hV : ∀ n k, Measurable (V n k))
    (hloc : RecordedVarianceLocallyConsistent M.toSamplerData t
      (limitCov M F t .evidence t .evidence) V) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n) * (stoppedTotal M hδ n ω - M.evidence) /
      Real.sqrt (recordedStopVariance M.toSamplerData δ V n ω)) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 1) := by
  obtain ⟨_,_,_,_,_,_,_,hstop⟩ := generalJointCLT M F (t+1) (by linarith)
  obtain ⟨u,_,_,hu,_,_,hc⟩ := hstop δ hδ
  obtain rfl := hu t ht heq
  obtain ⟨hindex,hclt⟩ := hc (by linarith)
  exact studentized_gaussian_rows (limitCov_evidence_pos M F ht.le) hclt
    (measurable_recordedStopVariance _ δ hV)
    (recordedStopVariance_consistent_of_local _ hloc hindex)

end NestedSampling
