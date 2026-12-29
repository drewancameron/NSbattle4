module

public import ParticleBatchDomination

/-! # Mean records and positive cutoffs for the two-death row

Both children contribute the same conditional mean. The record grows by
at most a factor 1 + 2 · 2^T / (N−2) per batch in expectation. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling EvidenceBounds
namespace ParticleReview.Batch
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem initial_label (M : Model d) (n : ℕ) (i : Label (n+1)) :
    MeasurePreserving (fun ω : Noise M n => ω.1 i) (runLaw M n) M.prior :=
  (measurePreserving_eval (fun _ : Label (n+1) => M.prior) i).comp
    (measurePreserving_fst (ν := Measure.infinitePi fun _ : ℕ => eventLaw M n))

theorem integrable_recordMean (n k : ℕ) {f : Point d → ℝ} (hf : BB f) :
    Integrable (fun ω => recordMean S n ω k f) (runLaw M n) :=
  .of_bound (measurable_recordMean S n k hf.meas).aestronglyMeasurable _
    (ae_of_all _ fun ω => abs_recordMean_le S n ω k hf.bound.choose_spec)

theorem integral_recordMean_zero (n : ℕ) {f : Point d → ℝ} (hf : BB f) :
    (∫ ω, recordMean S n ω 0 f ∂runLaw M n) = ∫ x, f x ∂M.prior := by
  have hint (i : Label (n+1)) :
      Integrable (fun ω : Noise M n => f (ω.1 i)) (runLaw M n) :=
    .of_bound (hf.meas.comp (initial_label M n i).measurable).aestronglyMeasurable _
      (ae_of_all _ fun ω => hf.bound.choose_spec _)
  have hlabel (i : Label (n+1)) :
      (∫ ω : Noise M n, f (ω.1 i) ∂runLaw M n) = ∫ x, f x ∂M.prior := by
    have h := initial_label M n i
    rw [← h.map_eq, integral_map h.measurable.aemeasurable hf.meas.aestronglyMeasurable]
  simp only [recordMean,Finset.range_zero,Finset.sum_empty,add_zero]
  rw [integral_div,integral_finsetSum _ (fun i _ => hint i)]
  simp [hlabel,Label,nsmul_eq_mul,population]
  field_simp

private theorem integral_prediction_div_le_record (n k : ℕ) {f : Point d → ℝ}
    (hf : BB f) (hp : 0 ≤ f) :
    (∫ ω, prediction S (live S n ω k) (ω.2 k).1 f ∂runLaw M n) / population (n+1) ≤
      (∫ ω, recordMean S n ω k (refreshEnvelope S.moves f) ∂runLaw M n) / (n+1 : ℝ) := by
  obtain ⟨hE,_,hbE⟩ := refreshEnvelope_properties S.moves S.markov_moves hf.meas hp hf.bound.choose_spec
  have hP := integrable_condExp.congr (condExp_birth_fst S n k hf)
  rw [← integral_div,← integral_div]
  exact integral_mono (hP.div_const _) ((integrable_recordMean S n k ⟨hE,_,hbE⟩).div_const _)
    (fun ω => prediction_div_le_record S n k ω hf.meas hp hf.bound.choose_spec)

theorem integral_recordMean_succ (n k : ℕ) {f : Point d → ℝ} (hf : BB f) :
    (∫ ω, recordMean S n ω (k+1) f ∂runLaw M n) =
      (∫ ω, recordMean S n ω k f ∂runLaw M n) +
      2 * ((∫ ω, prediction S (live S n ω k) (ω.2 k).1 f ∂runLaw M n) / population (n+1)) := by
  have h₁ : Integrable (fun ω => f (birth S n ω (k+1)).1) (runLaw M n) :=
    .of_bound (hf.meas.comp (measurable_birth S n (k+1)).fst).aestronglyMeasurable _
      (ae_of_all _ fun ω => hf.bound.choose_spec _)
  have h₂ : Integrable (fun ω => f (birth S n ω (k+1)).2) (runLaw M n) :=
    .of_bound (hf.meas.comp (measurable_birth S n (k+1)).snd).aestronglyMeasurable _
      (ae_of_all _ fun ω => hf.bound.choose_spec _)
  have hm := (history_fresh_preserving M n k).measurable.fst.comap_le
  have e₁ := (integral_condExp hm).symm.trans (integral_congr_ae (condExp_birth_fst S n k hf))
  have e₂ := (integral_condExp hm).symm.trans (integral_congr_ae (condExp_birth_snd S n k hf))
  have hsum : Integrable (fun ω => f (birth S n ω (k+1)).1 + f (birth S n ω (k+1)).2)
      (runLaw M n) := h₁.add h₂
  simp only [recordMean_succ]
  rw [integral_add (integrable_recordMean S n k hf) (hsum.div_const _),
    integral_div,integral_add h₁ h₂,e₁,e₂,add_div,two_mul]

theorem integral_recordMean_le (hπ : ∀ R ∈ S.moves, R.Invariant M.prior) (n k : ℕ)
    {f : Point d → ℝ} (hf : BB f) (hp : 0 ≤ f) :
    (∫ ω, recordMean S n ω k f ∂runLaw M n) ≤
      (1 + 2 * (2 : ℝ)^M.T / (n+1))^k * ∫ x, f x ∂M.prior := by
  induction k generalizing f with
  | zero => simpa using (integral_recordMean_zero S n hf).le
  | succ k ih =>
    obtain ⟨hE,hpE,hbE⟩ := refreshEnvelope_properties S.moves S.markov_moves hf.meas hp
      hf.bound.choose_spec
    have h := (integral_prediction_div_le_record S n k hf hp).trans
      (div_le_div_of_nonneg_right (ih ⟨hE,_,hbE⟩ hpE) (by positivity))
    rw [integral_refreshEnvelope M S.moves S.markov_moves hπ hf.meas hp hf.bound.choose_spec,
      S.length_moves] at h
    rw [integral_recordMean_succ S n k hf]
    apply (add_le_add (ih hf hp) (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))).trans_eq
    rw [pow_succ]
    ring


/-- At the smaller deleted rank, all N labels in the updated cloud
(including both newborns) belong to the closed cut. -/
theorem runLaw_real_threshold_le (hπR : ∀ R ∈ S.moves, R.Invariant M.prior) (n k : ℕ)
    {a : ℝ} (ha : a ∈ Icc 0 1) :
    (runLaw M n).real {ω | threshold S n ω k ≤ a} ≤
      (1 + 2 * (2 : ℝ)^M.T / (n+1))^(k+1) * a := by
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
    (ae_of_all _ fun ω => recordMean_nonneg S n ω (k+1) hn)
    (integrable_recordMean S n (k+1) hf) 1
  rw [one_mul] at h
  have hmean := integral_recordMean_le S hπR n (k+1) hf hn
  rw [show (∫ x, f x ∂M.prior) = a from (integral_indicator_one hs).trans hπ] at hmean
  apply le_trans _ (h.trans hmean)
  refine measureReal_mono ?_
  intro ω hω
  change 1 ≤ recordMean S n ω (k+1) f
  apply le_of_mul_le_mul_left _ (show 0 < population (n+1) by unfold population; positivity)
  rw [mul_one,recordMean_eq_live_add_deleted]
  have he (i : Label (n+1)) : f (live S n ω (k+1) i) = 1 :=
    indicator_of_mem (show live S n ω (k+1) i ∈ s from
      (mass_live_succ_le_threshold S n ω k i).trans hω) _
  refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun _ _ => add_nonneg (hn _) (hn _))
  simp [he,Label,population]

theorem ae_threshold_pos (hπ : ∀ R ∈ S.moves, R.Invariant M.prior) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M n, ∀ k, 0 < threshold S n ω k := by
  refine ae_all_iff.mpr fun k => ?_
  have h := runLaw_real_threshold_le S hπ n k (a := 0) (by simp)
  rw [mul_zero] at h
  rw [ae_iff]
  simpa [not_lt, ← measureReal_eq_zero_iff] using le_antisymm h measureReal_nonneg

end ParticleReview.Batch
