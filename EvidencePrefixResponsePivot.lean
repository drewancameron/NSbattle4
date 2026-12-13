module

public import EvidenceRecordedResponse
public import EvidencePrefixVariance
public import EvidencePrefixGridVariance
public import EvidenceRecordedStop
public import EvidenceRecordedOracleStop

/-! # Strict-stop evidence pivot from a response fitted to the observed prefix

Each event index has its own fit based only on data through that event.
The approximation criterion uses empirical mean absolute errors on the
initial and completed live clouds, with the same fit used for the entire
candidate prefix. No auxiliary random variables are needed for the pivot.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory Filter
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ}

/-- Only the realized prefixes near t require a common response envelope. -/
def PrefixResponseLocallyBounded (M : Model d) (t : ℝ)
    (G : (n k : ℕ) → EvidencePrefix d n k → ℝ → Point d → ℝ) : Prop :=
  ∃ ρ B : ℝ, 0 < ρ ∧ ∀ n k : ℕ, |(k : ℝ)/population n - t| ≤ ρ →
    ∀ ω, ∀ s ∈ Icc 0 ((k : ℝ)/population n), ∀ x,
      |G n k (recordedEvidencePrefix M.toSamplerData n k ω) s x| ≤ B

/-- The error budget for each candidate horizon includes the initial cloud
and a time integral on that prefix. The window can depend on tolerance. -/
def PrefixResponseErrorLocallyVanishes (M : Model d) (t : ℝ)
    (G : (n k : ℕ) → EvidencePrefix d n k → ℝ → Point d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ Tendsto (fun n => runLaw M.toSamplerData n
    {ω | ∃ k : ℕ, |(k : ℝ)/population n - t| < η ∧
      ε ≤ recordedResponseError M ((k : ℝ)/population n) n ω
        (G n k (recordedEvidencePrefix M.toSamplerData n k ω))}) atTop (𝓝 0)

/-- Transfer the local oracle theorem to a family fitted on the same prefixes. -/
theorem prefixEvidenceVariance_locallyConsistent_of_error (M : Model d) (F : Tests M m l)
    {t : ℝ} (ht : 0 < t)
    {G : (n k : ℕ) → EvidencePrefix d n k → ℝ → Point d → ℝ}
    (hG : ∀ n k, Measurable (Function.uncurry (Function.uncurry (G n k))))
    (hb : PrefixResponseLocallyBounded M t G) (he : PrefixResponseErrorLocallyVanishes M t G) :
    RecordedVarianceLocallyConsistent M.toSamplerData t (limitCov M F t .evidence t .evidence)
      (fun n k => prefixEvidenceVariance (G n k)) := by
  obtain ⟨ρ,B,hρ,hb⟩ := hb
  let C := max B (1 + (t + ρ))
  have hc : 0 < 4*C := mul_pos (by norm_num) ((by positivity : 0 < 1+(t+ρ)).trans_le
    (le_max_right _ _))
  intro ε hε
  obtain ⟨η,hη,herr⟩ := he (ε/2/(4*C)) (div_pos (half_pos hε) hc)
  obtain ⟨γ,hγ,hor⟩ := recordedOracleEvidenceVariance_local M F ht (ε/2) (half_pos hε)
  have hl := herr.add hor
  rw [add_zero] at hl
  refine ⟨min ρ (min η γ), lt_min hρ (lt_min hη hγ), ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => bot_le)
  intro n
  refine (measure_mono ?_).trans (measure_union_le _ _)
  rintro ω ⟨k,hk,hbad⟩
  obtain ⟨hr,hk'⟩ := lt_min_iff.mp hk
  obtain ⟨he',ho'⟩ := lt_min_iff.mp hk'
  let H := (k : ℝ)/population n
  let p := recordedEvidencePrefix M.toSamplerData n k ω
  have hH : 0 ≤ H := by unfold H population; positivity
  have hC : 1+H ≤ C := by
    have h : H - t < ρ := (abs_lt.mp hr).2
    exact le_trans (by linarith : 1+H ≤ 1+(t+ρ)) (le_max_right _ _)
  have hm : Measurable (Function.uncurry (G n k p)) :=
    (hG n k).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hbound (s) (hs : s ∈ Icc 0 H) (x) : |G n k p s x| ≤ C :=
    (hb n k hr.le ω s hs x).trans (le_max_left _ _)
  have hsub : |prefixEvidenceVariance (G n k) p - recordedOracleEvidenceVariance M H n ω| ≤
      4*C*recordedResponseError M H n ω (G n k p) := by
    rw [show prefixEvidenceVariance (G n k) p = recordedResponseVariance M H n ω (G n k p)
      from prefixEvidenceVariance_eq M ω (G n k)]
    exact recordedResponseVariance_sub_oracle_le M hH hC n ω hm hbound
  by_contra h
  have hx : recordedResponseError M H n ω (G n k p) < ε/2/(4*C) :=
    lt_of_not_ge fun h' => h (Or.inl ⟨k,he',h'⟩)
  have hy : |recordedOracleEvidenceVariance M H n ω - limitCov M F t .evidence t .evidence| < ε/2 :=
    lt_of_not_ge fun h' => h (Or.inr ⟨k,ho',h'⟩)
  exact (not_lt_of_ge hbad) ((abs_sub_le _ (recordedOracleEvidenceVariance M H n ω) _).trans_lt
    ((add_lt_add (hsub.trans_lt ((lt_div_iff₀' hc).mp hx)) hy).trans_eq (add_halves ε)))

/-- The variance sampled at the first strict stop converges to the
deterministic crossing variance on the physical row law. -/
theorem stoppedVariance_prefix_consistent_of_error (M : Model d) (F : Tests M m l)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t)
    {G : (n k : ℕ) → EvidencePrefix d n k → ℝ → Point d → ℝ}
    (hG : ∀ n k, Measurable (Function.uncurry (Function.uncurry (G n k))))
    (hb : PrefixResponseLocallyBounded M t G) (he : PrefixResponseErrorLocallyVanishes M t G)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |recordedStopVariance M.toSamplerData δ
        (fun i k => prefixEvidenceVariance (G i k)) n ω - limitCov M F t .evidence t .evidence|})
      atTop (𝓝 0) := by
  obtain ⟨_,_,_,_,_,_,_,hstop⟩ := generalJointCLT M F (t+1) (by linarith)
  obtain ⟨u,_,_,hu,_,_,hc⟩ := hstop δ hδ
  obtain rfl := hu t ht heq
  exact recordedStopVariance_consistent_of_local _
    (prefixEvidenceVariance_locallyConsistent_of_error M F ht hG hb he)
    (hc (by linarith)).1 ε hε

/-- The strict-stop pivot on the original run law, conditional on the local
empirical approximation criterion for the supplied prefix response. -/
theorem stoppedEvidence_prefix_pivot_of_error (M : Model d) (F : Tests M m l)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t)
    {G : (n k : ℕ) → EvidencePrefix d n k → ℝ → Point d → ℝ}
    (hG : ∀ n k, Measurable (Function.uncurry (Function.uncurry (G n k))))
    (hb : PrefixResponseLocallyBounded M t G) (he : PrefixResponseErrorLocallyVanishes M t G) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n) * (stoppedTotal M hδ n ω - M.evidence) /
      Real.sqrt (recordedStopVariance M.toSamplerData δ
        (fun i k => prefixEvidenceVariance (G i k)) n ω)) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 1) :=
  stoppedEvidence_recorded_pivot_of_local M F hδ ht heq
    (fun n k => measurable_prefixEvidenceVariance (F := G n k) (hG n k))
    (prefixEvidenceVariance_locallyConsistent_of_error M F ht hG hb he)

/-- A finite-sum strict-stop pivot. The response fitted for completed event
j is evaluated on the corresponding cloud throughout its time cell. -/
theorem stoppedEvidence_gridResponse_pivot_of_error (M : Model d) (F : Tests M m l)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t)
    {G : (n k : ℕ) → EvidencePrefix d n k → ℕ → Point d → ℝ}
    (hG : ∀ n k j, Measurable (fun z : EvidencePrefix d n k × Point d => G n k z.1 j z.2))
    (hb : PrefixResponseLocallyBounded M t (fun n k p s => G n k p (completed n s)))
    (he : PrefixResponseErrorLocallyVanishes M t (fun n k p s => G n k p (completed n s))) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n) * (stoppedTotal M hδ n ω - M.evidence) /
      Real.sqrt (recordedStopVariance M.toSamplerData δ
        (fun i k => prefixGridVariance (G i k)) n ω)) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 1) := by
  let R := fun n k (p : EvidencePrefix d n k) s => G n k p (completed n s)
  have hm (n k) : Measurable (Function.uncurry (Function.uncurry (R n k))) :=
    measurable_prefixGridResponse (hG n k)
  have hv : (fun n k => prefixEvidenceVariance (R n k)) =
      (fun n k => prefixGridVariance (G n k)) := by
    funext n k p
    exact prefixEvidenceVariance_eq_grid (G n k) p
  rw [← hv]
  exact stoppedEvidence_prefix_pivot_of_error M F hδ ht heq hm hb he

end NestedSampling
