module

public import ParticleBatchRecords
public import ParticleBatchBirth
public import RefreshEnvelope

/-! # Historical comparison for two simultaneous births

The bound holds on each history at the realized cutoff and charges each
surviving label once. Only integration of the envelope needs invariance. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Batch
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) (n k : ℕ)

private def completion (M : Model d) (n k : ℕ) (h : History M n k) : Noise M n :=
  (h.1, fun j => if hj : j < k then h.2.1 ⟨j,hj⟩ else
    (h.2.2,(0,fun _ => (0,0)),(0,fun _ => (0,0))))

private theorem measurable_completion : Measurable (completion M n k) := by
  apply measurable_fst.prodMk
  apply Measurable.of_eval
  intro j
  by_cases hj : j < k <;> simp [hj] <;> fun_prop

private theorem recordMean_completion (ω : Noise M n) (f : Point d → ℝ) :
    recordMean S n (completion M n k (history M n k ω)) k f = recordMean S n ω k f := by
  let ξ := completion M n k (history M n k ω)
  have he (j : ℕ) (hj : j < k) : ξ.2 j = ω.2 j := by simp [ξ,completion,history,hj]
  have hbirth (j : ℕ) (hj : j < k) : birth S n ξ (j+1) = birth S n ω (j+1) := by
    have hx := live_congr_history S n j (ω := ξ) (ω' := ω) rfl
      (fun i hi => he i (hi.trans hj))
    simp only [birth,Nat.add_sub_cancel,hx,he j hj]
  unfold recordMean
  refine congrArg (fun s => ((∑ i, f (ω.1 i)) + s) / population (n+1)) ?_
  apply Finset.sum_congr rfl
  intro j hj
  rw [hbirth j (Finset.mem_range.mp hj)]

theorem measurable_recordMean_history {f : Point d → ℝ} (hf : Measurable f) :
    Measurable[MeasurableSpace.comap (history M n k) inferInstance]
      (fun ω => recordMean S n ω k f) := by
  simpa only [Function.comp_def,recordMean_completion] using
    ((measurable_recordMean S n k hf).comp (measurable_completion n k)).comp
      (comap_measurable (history M n k))

theorem prediction_div_le_record (ω : Noise M n)
    {f : Point d → ℝ} (hf : Measurable f) (hp : 0 ≤ f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    prediction S (live S n ω k) (ω.2 k).1 f / population (n+1) ≤
      recordMean S n ω k (refreshEnvelope S.moves f) / (n+1 : ℝ) := by
  obtain ⟨_,hpE,_⟩ := refreshEnvelope_properties S.moves S.markov_moves hf hp hb
  unfold prediction
  rw [div_div,mul_comm,← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by unfold population; positivity),mul_comm]
  refine le_trans ?_ (survivorSum_le_record S n ω k hpE)
  exact Finset.sum_le_sum fun _ _ =>
    (refreshProduct_le_envelope M S.moves S.markov_moves _ hf hp hb).2 _

end ParticleReview.Batch
