module

public import ParticleLatePosteriorInverse

/-! # Mean consistency under an exceptional-event bound

On rows with small evidence the fitted posterior variance may be large.
Split off an integrable random remainder and a polynomial deterministic
bound. On the complementary event the actual fit is dominated by a
bounded-mark Gram entry. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {f : Point d → ℝ} {B V C L : ℝ}
  {U : ∀ n, Noise M.toSamplerData n → ℝ} {k : EventRule M}

private theorem mean_outside (h : PosteriorConsistent M U V)
    {A : ∀ n, Set (Noise M.toSamplerData n)} (hm : ∀ n, MeasurableSet (A n))
    (ha : Tendsto (fun n => (runLaw M.toSamplerData n).real (A n)) atTop (𝓝 0)) :
    PosteriorConsistent M (fun n => (A n)ᶜ.indicator (U n)) V := by
  have ht := ENNReal.tendsto_ofReal ha
  rw [ENNReal.ofReal_zero] at ht
  have ht' : Tendsto (fun n => runLaw M.toSamplerData n (A n)) atTop (𝓝 0) := by
    refine ht.congr' (.of_forall fun n => ?_)
    exact ofReal_measureReal
  refine ⟨fun n => (h.meas n).indicator (hm n).compl,fun ε hε => ?_⟩
  have hu := (h.tends ε hε).add ht'
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => bot_le)
  intro n
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  by_cases hw : ω ∈ A n
  · exact Or.inr hw
  · rw [mem_ofPred_eq,indicator_of_mem (mem_compl hw)] at hω
    exact Or.inl hω

private theorem mean_add_error {Y X : ∀ n, Noise M.toSamplerData n → ℝ}
    (hm : ∀ n, Measurable (U n)) (hy : G3MeanConsistency M Y V)
    (hi : ∀ n, Integrable (X n) (runLaw M.toSamplerData n))
    (he : ∀ n, (∫ ω, X n ω ∂runLaw M.toSamplerData n) ≤ C / population n)
    (hu : ∀ n ω, |U n ω - V| ≤ |Y n ω - V| + X n ω) :
    G3MeanConsistency M U V := by
  have hbound : ∀ᶠ n in atTop,
      Integrable (fun ω => |U n ω - V|) (runLaw M.toSamplerData n) ∧
      (∫ ω, |U n ω - V| ∂runLaw M.toSamplerData n) ≤
        (∫ ω, |Y n ω - V| ∂runLaw M.toSamplerData n) + C / population n := by
    filter_upwards [hy.integrable] with n hn
    have hg := hn.add (hi n)
    have hf : Integrable (fun ω => |U n ω - V|) (runLaw M.toSamplerData n) :=
      hg.mono' (continuous_abs.measurable.comp ((hm n).sub_const _)).aestronglyMeasurable
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs,abs_abs]; exact hu n ω)
    refine ⟨hf,(integral_mono hf hg (hu n)).trans ?_⟩
    simp only [Pi.add_apply]
    rw [integral_add hn (hi n)]
    exact add_le_add_right (he n) _
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have ht := hy.mean.add (hN.const_div_atTop C)
  rw [add_zero] at ht
  exact ⟨hbound.mono fun _ hn => hn.1,squeeze_zero'
    (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    (hbound.mono fun _ hn => hn.2) ht⟩

/-- An arbitrary consistent quantity bounded by the posterior variance
inherits mean convergence when its polynomial excess has vanishing mean. -/
theorem posteriorVariance_mean_of_excess (bf : ∀ x, |f x| ≤ B)
    (h : PosteriorConsistent M U V)
    (hu : ∀ n ω, |U n ω| ≤ gridPosteriorVariance M f n ω (k n ω))
    (hC : 0 ≤ C)
    (hx : ∀ n, ∃ X : Noise M.toSamplerData n → ℝ,
      Integrable X (runLaw M.toSamplerData n) ∧ (∀ ω, 0 ≤ X ω) ∧
      (∫ ω, X ω ∂runLaw M.toSamplerData n) ≤ L / population n ∧
      ∀ ω, |U n ω| ≤ C * population n ^ 6 + X ω) :
    G3MeanConsistency M U V := by
  let S := RefreshSchedule.gaussian M
  let A := fun n => {ω | ∃ j, M.evidence / 2 ≤ |gridTotal S M.likelihood n ω j - M.evidence|}
  let Y := fun n => (A n)ᶜ.indicator (U n)
  have hZ : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hL := EvidenceBounds.likelihood M
  have hr := RefreshSchedule.gaussian_reversible M
  have hm n : MeasurableSet (A n) :=
    measurableSet_gridTotal_deviation S hL.meas (M.evidence / 2) n
  have hy : PosteriorConsistent M Y V := mean_outside h hm
    (gridTotal_uniform_lln S hr hL.meas hL.bound.choose_spec (half_pos hZ))
  have hB := (abs_nonneg _).trans (bf 0)
  have hmean : G3MeanConsistency M Y V := by
    refine g3_variance_mean S (B := 2*B/(M.evidence/2)) hy ?_
    intro n ω
    by_cases hw : ω ∈ (A n)ᶜ
    · unfold Y
      rw [indicator_of_mem hw]
      have hz : M.evidence/2 ≤ gridTotal S M.likelihood n ω (k n ω) := by
        have hh : |gridTotal S M.likelihood n ω (k n ω) - M.evidence| < M.evidence/2 :=
          lt_of_not_ge fun h' => hw ⟨k n ω,h'⟩
        linarith only [(abs_lt.mp hh).1]
      obtain ⟨g,bg,hg⟩ := posterior_score_representation M bf n ω (k n ω)
      exact ⟨g,k n ω,fun x => (bg x).trans
        (div_le_div_of_nonneg_left (by positivity) (half_pos hZ) hz),(hu n ω).trans_eq hg⟩
    · refine ⟨fun _ => 0,0,fun x => by rw [abs_zero]; positivity,?_⟩
      unfold Y
      rw [indicator_of_notMem hw,abs_zero,lateCov]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
        (by unfold population; positivity)
  obtain ⟨D,_,hd⟩ := gridTotal_uniform_bound S hr hL.meas hL.bound.choose_spec
    (half_pos hZ) 14 (by decide)
  choose X hi hn he hb using hx
  let R := fun n => (A n).indicator (fun _ => C * population n ^ 6)
  refine mean_add_error (X := fun n ω => R n ω + X n ω) (C := D*C + L)
    h.meas hmean (fun n => ((integrable_const _).indicator (hm n)).add (hi n)) ?_ ?_
  · intro n
    have hp : 0 < population n := by unfold population; positivity
    unfold R
    rw [integral_add ((integrable_const _).indicator (hm n)) (hi n),
      integral_indicator_const _ (hm n),smul_eq_mul,add_div]
    apply add_le_add _ (he n)
    refine (mul_le_mul_of_nonneg_right (hd n) (by positivity : 0 ≤ C * population n ^ 6)).trans_eq ?_
    rw [show (14:ℕ) = 2*7 by decide,pow_mul,Real.sq_sqrt hp.le]
    field_simp
  · intro n ω
    unfold Y R
    by_cases hw : ω ∈ A n
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hw),indicator_of_mem hw,zero_sub,abs_neg]
      linarith only [abs_sub (U n ω) V,hb n ω]
    · rw [indicator_of_mem (mem_compl hw),indicator_of_notMem hw,zero_add]
      exact le_add_of_nonneg_right (hn n ω)

end ParticleReview.Shrinking
