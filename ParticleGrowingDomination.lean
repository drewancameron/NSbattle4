module

public import ParticleGrowingRecords
public import ParticleGrowingBirth
public import ParticleGrowingPrediction
public import RefreshEnvelope

/-! # Historical comparison for each child of a frozen batch

The bound holds on each history at the realized cutoff and charges each
surviving label once. Only integration of the envelope needs invariance. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M) (k : Width n) (j : ℕ)

private def completion (M : Model d) (k : Width n) (j : ℕ) (h : History M k j) : Noise M k :=
  (h.1, fun l => if hj : l < j then h.2.1 ⟨l,hj⟩ else
    (h.2.2,fun _ => (0,fun _ => (0,0))))

private theorem measurable_completion : Measurable (completion M k j) := by
  apply measurable_fst.prodMk
  apply Measurable.of_eval
  intro l
  by_cases hj : l < j <;> simp [hj] <;> fun_prop

private theorem recordMean_completion (ω : Noise M k) (f : Point d → ℝ) :
    recordMean S k (completion M k j (history M k j ω)) j f = recordMean S k ω j f := by
  let ξ := completion M k j (history M k j ω)
  have he (l : ℕ) (hj : l < j) : ξ.2 l = ω.2 l := by simp [ξ,completion,history,hj]
  have hbirth (l : ℕ) (hj : l < j) : birth S k ξ (l+1) = birth S k ω (l+1) := by
    have hx := live_congr_history S k l (ω := ξ) (ω' := ω) rfl
      (fun i hi => he i (hi.trans hj))
    simp only [birth,Nat.add_sub_cancel,hx,he l hj]
  unfold recordMean
  refine congrArg (fun s => ((∑ i, f (ω.1 i)) + s) / population n) ?_
  apply Finset.sum_congr rfl
  intro l hj
  rw [hbirth l (Finset.mem_range.mp hj)]

theorem measurable_recordMean_history {f : Point d → ℝ} (hf : Measurable f) :
    Measurable[historyFiltration M k j]
      (fun ω => recordMean S k ω j f) := by
  simpa only [Function.comp_def,recordMean_completion] using!
    ((measurable_recordMean S k j hf).comp (measurable_completion k j)).comp
      (comap_measurable (history M k j))

theorem prediction_div_le_record (ω : Noise M k)
    {f : Point d → ℝ} (hf : Measurable f) (hp : 0 ≤ f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    prediction S k (live S k ω j) (ω.2 j).1 f / population n ≤
      recordMean S k ω j (refreshEnvelope S.moves f) / (↑(n-k.val : ℕ)+1 : ℝ) := by
  obtain ⟨_,hpE,_⟩ := refreshEnvelope_properties S.moves S.markov_moves hf hp hb
  rw [prediction_eq_average S k _ _ ⟨hf,_,hb⟩]
  rw [div_div,mul_comm,← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by unfold population; positivity),mul_comm]
  refine le_trans ?_ (survivorSum_le_record S k ω j hpE)
  exact Finset.sum_le_sum fun _ _ =>
    (refreshProduct_le_envelope M S.moves S.markov_moves _ hf hp hb).2 _

end ParticleReview.Growing
