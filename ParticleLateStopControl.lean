module

public import ParticleLateStopRemainder
public import ParticleLateMaximal

/-! # Four simultaneous bounds on the Gaussian row

Two strict rank indicators bracket the current maximum and the assigned
mass. The other marks are the likelihood and a bounded deterministic test.
All four may be read at the uncapped, data-dependent stop.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ}

private theorem probability_exception {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {C D : ℝ} (hD : 0 < D) {Y : Ω → ℝ} (h : L2Cap μ Y C) :
    ∃ E : Set Ω, μ.real E ≤ C / D ∧ ∀ ω, ω ∉ E → Y ω < D := by
  obtain ⟨U,hu,hb,hle⟩ := h
  refine ⟨{ω | D ≤ ‖U ω‖},?_,fun ω hω => (hle ω).trans_lt
    ((le_abs_self _).trans_lt (lt_of_not_ge hω))⟩
  rw [le_div_iff₀' hD]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hu.integrable (by norm_num)).norm D).trans ((late_integral_norm_le hu).trans hb)

private theorem stop_rank_cut {a b D : ℝ} {n k : ℕ} {ω : Noise M.toSamplerData n}
    (hA : b + D / Real.sqrt (population n) ≤ a) (hv : remainingWeight n k ≤ b)
    (ht : Real.sqrt (population n) *
      |gridTotal (.gaussian M) (rankMark M a) n ω (k+1) - a| < D) :
    (RefreshSchedule.gaussian M).currentMass n ω k < a := by
  by_contra! h
  have hs := rankMark_before (.gaussian M) h (Nat.lt_succ_self k)
  have hw : remainingWeight n (k+1) ≤ remainingWeight n k := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast
    linarith
  have hr : 0 < Real.sqrt (population n) := by unfold population; positivity
  have he := (lt_div_iff₀' hr).mpr ht
  linarith only [hA, hv, hs, hw, (abs_lt.mp he).1]

/-- Tightness of the normalized remainder allows any positive threshold
that dominates the target fraction. -/
theorem normalizedRemainder_scaled_tail (hδ : ∀ n, 0 < δ n) {u : ℕ → ℝ} {η : ℝ}
    (hu : ∀ n, 0 < u n) (hl : Tendsto (fun n => (δ n / (1+δ n)) / u n) atTop (𝓝 0))
    (hη : 0 < η) :
    ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      u n ≤ δ n / (1+δ n) * Real.sqrt (population n) *
        |normalizedRemainder M δ n ω - M.evidence|} ≤ η := by
  obtain ⟨C,hC,hc⟩ := gaussian_allTotal_index M (EvidenceBounds.likelihood M).meas
    (fun x => (abs_of_pos (M.likelihood_pos x)).trans_le (M.likelihood_le_one x))
  have hlim := hl.mul_const (C+1)
  rw [zero_mul] at hlim
  filter_upwards [hlim.eventually_lt_const hη] with n hn
  let K := fun ω => stopIndex M.toSamplerData n ω (δ n)
  let T := fun ω => total M.toSamplerData n ω (K ω)
  let R := Real.sqrt (population n)
  have hR : 0 < R := by unfold R population; positivity
  have hp : 1 ≤ R := by
    unfold R population
    exact Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hgap (ω) : R * |normalizedRemainder M δ n ω - T ω| ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (normalizedRemainder_gap M hδ n ω) hR.le).trans
    rw [← mul_div_assoc,mul_one,div_le_one (by unfold population; positivity)]
    have : R ^ 2 = population n := Real.sq_sqrt (by unfold population; positivity)
    nlinarith
  have hcap : L2Cap (runLaw M.toSamplerData n) (fun ω => R * |T ω - M.evidence|) C := by
    apply (hc n K).upper
    intro ω
    have he : gridTotal (.gaussian M) M.likelihood n ω (K ω) = T ω :=
      RefreshSchedule.gaussian_total M n ω (K ω)
    rw [he,abs_mul,abs_of_pos hR]
    exact le_rfl
  have hbn := (div_pos (hδ n) (add_pos one_pos (hδ n))).le
  obtain ⟨E,hE,he⟩ := probability_exception (hu n)
    ((hcap.add (L2Cap.const _ zero_le_one)).mul hbn)
  rw [div_mul_eq_mul_div] at hn
  refine (measureReal_mono ?_).trans (hE.trans hn.le)
  intro ω hω
  by_contra hn'
  apply (he ω hn').not_ge
  refine le_trans hω ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hbn
  have h := mul_le_mul_of_nonneg_left
    (abs_sub_le (normalizedRemainder M δ n ω) (T ω) M.evidence) hR.le
  rw [mul_add,add_comm] at h
  exact h.trans (add_le_add le_rfl (hgap ω))

theorem normalizedRemainder_tail (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    {D η : ℝ} (hD : 0 < D) (hη : 0 < η) :
    ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      D ≤ δ n / (1+δ n) * Real.sqrt (population n) *
        |normalizedRemainder M δ n ω - M.evidence|} ≤ η := by
  apply normalizedRemainder_scaled_tail M hδ (fun _ => hD) _ hη
  simpa only [zero_div] using! (hd.div (hd.const_add 1) (by norm_num)).div_const D

/-- An outer probability bound on every deterministic unit mark supported
inside a fixed cut. The event supremum includes all completed indices. -/
def SmallCutBound (n : ℕ) (A D η : ℝ) : Prop :=
  ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
    (∀ x, A ≤ M.mass x → f x = 0) →
    (runLaw M.toSamplerData n).real {ω | ∃ k : ℕ, D ≤ Real.sqrt (population n) *
      |gridTotal (.gaussian M) f n ω k - ∫ x, f x ∂M.prior|} ≤ η

theorem gaussian_stop_control (hδ : ∀ n, 0 < δ n) (n : ℕ) {a A D η : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (haA : a ≤ A) (hA : A ∈ Icc (0:ℝ) 1)
    (hb : δ n / (1 + δ n) + D / Real.sqrt (population n) ≤ A)
    (hs : SmallCutBound M n A D η)
    (hr : (runLaw M.toSamplerData n).real {ω |
      D ≤ δ n / (1+δ n) * Real.sqrt (population n) *
        |normalizedRemainder M δ n ω - M.evidence|} ≤ η)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    (hfa : ∀ x, A ≤ M.mass x → f x = 0) (hz : (∫ x, f x ∂M.prior) = 0) :
    ∃ E, (runLaw M.toSamplerData n).real E ≤ 4 * η ∧ ∀ ω, ω ∉ E →
      let k := stopIndex M.toSamplerData n ω (δ n)
      let R := Real.sqrt (population n)
      (RefreshSchedule.gaussian M).currentMass n ω k < A ∧
      δ n / (1+δ n) * R * |normalizedRemainder M δ n ω - M.evidence| ≤ D ∧
      R * |gridTotal (.gaussian M) (rankMark M a) n ω k - a| ≤ D ∧
      R * |gridTotal (.gaussian M) f n ω k| ≤ D := by
  have h1 := hs (rankMark_measurable M A) (rankMark_bound M A)
    (fun x hx => by simp [rankMark,cutTest,hx.not_gt])
  have h2 := hs (rankMark_measurable M a) (rankMark_bound M a)
    (fun x hx => by simp [rankMark,cutTest,(haA.trans hx).not_gt])
  have h3 := hs hf bf hfa
  rw [integral_rankMark M hA] at h1
  rw [integral_rankMark M ha] at h2
  simp only [hz,sub_zero] at h3
  have h12 := (measureReal_union_le _ _).trans (add_le_add h1 h2)
  have h34 := (measureReal_union_le _ _).trans (add_le_add h3 hr)
  have hE := (measureReal_union_le _ _).trans (add_le_add h12 h34)
  refine ⟨_,hE.trans (by linarith),?_⟩
  intro ω hω k R
  have hv : remainingWeight n k ≤ δ n / (1 + δ n) := by
    simpa only [k,index,PositivePayoff.likelihood_index,RefreshSchedule.gaussian_stopIndex] using
      (weight_lt (.gaussian M) (hδ n) n ω).le
  refine ⟨stop_rank_cut M hb hv (lt_of_not_ge fun h => hω (.inl (.inl ⟨k+1,h⟩))),
    (lt_of_not_ge fun h => hω (.inr (.inr h))).le,
    (lt_of_not_ge fun h => hω (.inl (.inr ⟨k,h⟩))).le,
    (lt_of_not_ge fun h => hω (.inr (.inl ⟨k,h⟩))).le⟩

end ParticleReview.Shrinking
