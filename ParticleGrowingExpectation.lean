module

public import ParticleGrowingDomination

/-! # Mean records and positive cutoffs for arbitrary batch widths

All K children contribute the same conditional mean. The record grows by
at most a factor 1 + K · 2^T / (N−K) per batch in expectation. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling EvidenceBounds
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem initial_label (M : Model d) (k : Width n) (i : Label n) :
    MeasurePreserving (fun ω : Noise M k => ω.1 i) (runLaw M k) M.prior :=
  (measurePreserving_eval (fun _ : Label n => M.prior) i).comp
    (measurePreserving_fst (ν := Measure.infinitePi fun _ : ℕ => eventLaw M k))

theorem integrable_recordMean (k : Width n) (j : ℕ) {f : Point d → ℝ} (hf : BB f) :
    Integrable (fun ω => recordMean S k ω j f) (runLaw M k) :=
  .of_bound (measurable_recordMean S k j hf.meas).aestronglyMeasurable _
    (ae_of_all _ fun ω => abs_recordMean_le S k ω j hf.bound.choose_spec)

theorem integral_recordMean_zero (k : Width n) {f : Point d → ℝ} (hf : BB f) :
    (∫ ω, recordMean S k ω 0 f ∂runLaw M k) = ∫ x, f x ∂M.prior := by
  have hint (i : Label n) :
      Integrable (fun ω : Noise M k => f (ω.1 i)) (runLaw M k) :=
    .of_bound (hf.meas.comp (initial_label M k i).measurable).aestronglyMeasurable _
      (ae_of_all _ fun ω => hf.bound.choose_spec _)
  have hlabel (i : Label n) :
      (∫ ω : Noise M k, f (ω.1 i) ∂runLaw M k) = ∫ x, f x ∂M.prior := by
    have h := initial_label M k i
    rw [← h.map_eq, integral_map h.measurable.aemeasurable hf.meas.aestronglyMeasurable]
  simp only [recordMean,Finset.range_zero,Finset.sum_empty,add_zero]
  rw [integral_div,integral_finsetSum _ (fun i _ => hint i)]
  simp [hlabel,Label,nsmul_eq_mul,population]
  field_simp

private theorem integral_prediction_div_le_record (k : Width n) (j : ℕ) {f : Point d → ℝ}
    (hf : BB f) (hp : 0 ≤ f) :
    (∫ ω, prediction S k (live S k ω j) (ω.2 j).1 f ∂runLaw M k) / population n ≤
      (∫ ω, recordMean S k ω j (refreshEnvelope S.moves f) ∂runLaw M k) / (↑(n-k.val : ℕ)+1 : ℝ) := by
  obtain ⟨hE,_,hbE⟩ := refreshEnvelope_properties S.moves S.markov_moves hf.meas hp hf.bound.choose_spec
  have hP := integrable_condExp.congr (condExp_child S k j 0 hf)
  rw [← integral_div,← integral_div]
  exact integral_mono (hP.div_const _) ((integrable_recordMean S k j ⟨hE,_,hbE⟩).div_const _)
    (fun ω => prediction_div_le_record S k j ω hf.meas hp hf.bound.choose_spec)

theorem integral_recordMean_succ (k : Width n) (j : ℕ) {f : Point d → ℝ} (hf : BB f) :
    (∫ ω, recordMean S k ω (j+1) f ∂runLaw M k) =
      (∫ ω, recordMean S k ω j f ∂runLaw M k) +
      (width k : ℝ) * ((∫ ω, prediction S k (live S k ω j) (ω.2 j).1 f ∂runLaw M k) / population n) := by
  have hy (i : Slot k) : Integrable (fun ω => f (birth S k ω (j+1) i)) (runLaw M k) :=
    .of_bound (hf.meas.comp ((measurable_pi_apply i).comp
      (measurable_birth S k (j+1)))).aestronglyMeasurable _
      (ae_of_all _ fun ω => hf.bound.choose_spec _)
  have hh (i : Slot k) := (integral_condExp ((childFiltration M k).le (childIndex k j i))).symm.trans
    (integral_congr_ae (condExp_child S k j i hf))
  have hsum : Integrable (fun ω => ∑ i, f (birth S k ω (j+1) i)) (runLaw M k) :=
    integrable_finsetSum _ (fun i _ => hy i)
  simp only [recordMean_succ]
  rw [integral_add (integrable_recordMean S k j hf) (hsum.div_const _), integral_div,
    integral_finsetSum _ (fun i _ => hy i)]
  simp only [hh,Finset.sum_const,Finset.card_univ,Slot,width,Fintype.card_fin,nsmul_eq_mul,
    mul_div_assoc]

theorem integral_recordMean_le (hπ : ∀ R ∈ S.moves, R.Invariant M.prior) (k : Width n) (j : ℕ)
    {f : Point d → ℝ} (hf : BB f) (hp : 0 ≤ f) :
    (∫ ω, recordMean S k ω j f ∂runLaw M k) ≤
      (1 + width k * (2 : ℝ)^M.T / (↑(n-k.val : ℕ)+1))^j * ∫ x, f x ∂M.prior := by
  induction j generalizing f with
  | zero => simpa using (integral_recordMean_zero S k hf).le
  | succ j ih =>
    obtain ⟨hE,hpE,hbE⟩ := refreshEnvelope_properties S.moves S.markov_moves hf.meas hp
      hf.bound.choose_spec
    have h := (integral_prediction_div_le_record S k j hf hp).trans
      (div_le_div_of_nonneg_right (ih ⟨hE,_,hbE⟩ hpE) (by positivity))
    rw [integral_refreshEnvelope M S.moves S.markov_moves hπ hf.meas hp hf.bound.choose_spec,
      S.length_moves] at h
    rw [integral_recordMean_succ S k j hf]
    apply (add_le_add (ih hf hp) (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (width k)))).trans_eq
    rw [pow_succ]
    ring


/-- At the smallest deleted rank, all N labels in the updated cloud
(including all K newborns) belong to the closed cut. -/
theorem runLaw_real_threshold_le (hπR : ∀ R ∈ S.moves, R.Invariant M.prior) (k : Width n) (j : ℕ)
    {a : ℝ} (ha : a ∈ Icc 0 1) :
    (runLaw M k).real {ω | threshold S k ω j ≤ a} ≤
      (1 + width k * (2 : ℝ)^M.T / (↑(n-k.val : ℕ)+1))^(j+1) * a := by
  let s := M.mass ⁻¹' Iic a
  have hs : MeasurableSet s := M.measurable_mass measurableSet_Iic
  have hπ : M.prior.real s = a := by
    change M.prior.real (M.mass ⁻¹' Iic a) = _
    rw [← map_measureReal_apply M.measurable_mass measurableSet_Iic, M.map_mass,
      ← measureReal_congr Iio_ae_eq_Iic, measureReal_def, Measure.restrict_apply measurableSet_Iio,
      Iio_inter_Ioo, min_eq_left ha.2, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ha.1]
  let f := s.indicator (1 : Point d → ℝ)
  have hn : 0 ≤ f := indicator_nonneg fun _ _ => zero_le_one
  have hf : BB f := ⟨measurable_one.indicator hs,1,fun x => by
    by_cases hx : x ∈ s <;> simp [f,hx]⟩
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => recordMean_nonneg S k ω (j+1) hn)
    (integrable_recordMean S k (j+1) hf) 1
  rw [one_mul] at h
  have hmean := integral_recordMean_le S hπR k (j+1) hf hn
  rw [show (∫ x, f x ∂M.prior) = a from (integral_indicator_one hs).trans hπ] at hmean
  apply le_trans _ (h.trans hmean)
  refine measureReal_mono ?_
  intro ω hω
  change 1 ≤ recordMean S k ω (j+1) f
  apply le_of_mul_le_mul_left _ (show 0 < population n by unfold population; positivity)
  rw [mul_one,recordMean_eq_live_add_deleted]
  have he (i : Label n) : f (live S k ω (j+1) i) = 1 :=
    indicator_of_mem (show live S k ω (j+1) i ∈ s from
      (mass_live_succ_le_threshold S k ω j i).trans hω) _
  refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hn _)
  simp [he,Label,population]

theorem ae_threshold_pos (hπ : ∀ R ∈ S.moves, R.Invariant M.prior) (k : Width n) :
    ∀ᵐ ω ∂runLaw M k, ∀ j, 0 < threshold S k ω j := by
  refine ae_all_iff.mpr fun j => ?_
  have h := runLaw_real_threshold_le S hπ k j (a := 0) (by simp)
  rw [mul_zero] at h
  rw [ae_iff]
  simpa [not_lt, ← measureReal_eq_zero_iff] using le_antisymm h measureReal_nonneg

end ParticleReview.Growing
