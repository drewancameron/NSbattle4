module

public import ParticleLateMaximal
public import ParticleLatePosteriorMark

/-! # Posterior linearization in row L²

At every event the exact error of linearization is a product of the
posterior error and the relative evidence error. Use the maximal second
moment for one factor and a uniform fourth-order probability estimate
for a fixed deviation of the other. This avoids inverse moments of the
realized evidence. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {f : Point d → ℝ} {B : ℝ}

private theorem small_indicator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s)
    {q A C : ℝ} (hq : 0 < q) (hC : 0 ≤ C) (hA : 0 ≤ A) (hb : μ.real s ≤ C / q^4) :
    L2Cap μ (s.indicator fun _ => q * A) (A * Real.sqrt C / q) := by
  let U := s.indicator fun _ => q * A
  refine ⟨U,(memLp_const _).indicator hs.nullMeasurableSet,?_,fun _ => le_rfl⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [lpNorm_two_sq_eq_integral_sq _ (measurable_const.indicator hs)]
  have he : (fun ω => U ω ^ 2) = s.indicator (fun _ => (q*A)^2) := by
    funext ω
    by_cases h : ω ∈ s <;> simp [U,h]
  rw [he,integral_indicator_const _ hs,smul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans_eq
  rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt hC]
  field_simp

/-- Uniform over arbitrary finite observation rules, including the
original uncapped stop. The rule may read the whole infinite stream. -/
theorem gaussian_posterior_delta (M : Model d) (hf : Measurable f) (bf : ∀ x, |f x| ≤ B) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k : Noise M.toSamplerData n → ℕ,
      L2Cap (runLaw M.toSamplerData n) (fun ω => |Real.sqrt (population n) *
        (gridPosterior (.gaussian M) f n ω (k ω) - posteriorMean M f -
          gridTotal (.gaussian M) (posteriorInfluence M f) n ω (k ω))|) ε := by
  let S := RefreshSchedule.gaussian M
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have bl := (PositivePayoff.likelihood M).bounded
  obtain ⟨D,hD,hd⟩ := gaussian_allTotal_index M (EvidenceBounds.likelihood M).meas bl
  intro ε hε
  let η := ε / 2 * M.evidence / D
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨C,hC,hc⟩ := gridPosterior_uniform_bound S (RefreshSchedule.gaussian_reversible M)
    hf bf hη 4 (by decide)
  let A := (B + |posteriorMean M f|) * (1 + |M.evidence|) / M.evidence
  have hB := (abs_nonneg _).trans (bf 0)
  have hA : 0 ≤ A := by unfold A; positivity
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have ht := (Real.tendsto_sqrt_atTop.comp hN).const_div_atTop (A * Real.sqrt C)
  filter_upwards [ht.eventually_lt_const (half_pos hε)] with n hn
  intro k
  let q := Real.sqrt (population n)
  have hq : 0 < q := by unfold q population; positivity
  let s := {ω | ∃ i, η ≤ |gridPosterior S f n ω i - posteriorMean M f|}
  have hs := small_indicator (measurableSet_gridPosterior_deviation S hf η n) hq hC hA (hc n)
  have h0 := ((hd n k).mul (div_nonneg hη.le hz.le)).add hs
  apply (h0.weaken ?_).upper
  · intro ω
    let e := gridPosterior S f n ω (k ω) - posteriorMean M f
    let z := gridTotal S M.likelihood n ω (k ω)
    rw [posteriorInfluence_total]
    change |q * (e - e * (z / M.evidence))| ≤
      η / M.evidence * |q * (z - M.evidence)| + s.indicator (fun _ => q*A) ω
    rw [show q * (e - e * (z / M.evidence)) =
        -(e / M.evidence * (q * (z - M.evidence))) by field_simp; ring,
      abs_neg,abs_mul,abs_div,abs_of_pos hz]
    by_cases hw : ω ∈ s
    · rw [indicator_of_mem hw]
      apply le_add_of_nonneg_of_le (by positivity)
      rw [abs_mul,abs_of_pos hq]
      have he := (abs_sub ..).trans (add_le_add (abs_gridPosterior S bf n ω (k ω))
        (le_refl |posteriorMean M f|))
      have he' : |e| ≤ B + |posteriorMean M f| := he
      have hz' : |z - M.evidence| ≤ 1 + |M.evidence| := (abs_sub ..).trans
        (add_le_add (abs_gridTotal S bl n ω (k ω)) le_rfl)
      refine (mul_le_mul (div_le_div_of_nonneg_right he' hz.le)
        (mul_le_mul_of_nonneg_left hz' hq.le) (by positivity) (by positivity)).trans_eq ?_
      unfold A
      ring
    · rw [indicator_of_notMem hw,add_zero]
      have he : |e| ≤ η := (lt_of_not_ge fun h => hw ⟨k ω,h⟩).le
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he hz.le) (abs_nonneg _)
  · rw [show η / M.evidence * D = ε/2 by unfold η; field_simp]
    exact (add_le_add le_rfl hn.le).trans_eq (add_halves ε)

end ParticleReview.Shrinking
