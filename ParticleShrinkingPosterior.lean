module

public import ParticleShrinkingIndex
public import ParticleShrinkingTotal

/-! # Uniform posterior consistency at all completed indices

The numerator uses the exact deletion widths and the post-event live
remainder for the likelihood times a signed mark. The denominator is the
same total for the likelihood alone. Its realized value is strictly positive
even at initialization. Continuity of division at the population target
transfers the two uniform probability bounds to the ratio. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {f : Point d → ℝ} {B ε : ℝ}

def posteriorMean (M : Model d) (f : Point d → ℝ) : ℝ :=
  (∫ x, M.likelihood x * f x ∂M.prior) / M.evidence

def gridPosterior (f : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  gridTotal S (fun x => M.likelihood x * f x) n ω k / gridTotal S M.likelihood n ω k

theorem gridTotal_likelihood_pos (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    0 < gridTotal S M.likelihood n ω k := by
  apply add_pos_of_nonneg_of_pos
  · exact Finset.sum_nonneg fun i _ =>
      (mul_pos (eventWeight_succ_pos n i) (M.likelihood_pos _)).le
  · exact mul_pos (Real.exp_pos _) (liveMean_pos S n ω k)

theorem measurable_gridPosterior (hf : Measurable f) (n k : ℕ) :
    Measurable (fun ω => gridPosterior S f n ω k) :=
  (measurable_gridTotal S ((PositivePayoff.likelihood M).measurable.mul hf) n k).div
    (measurable_gridTotal S (PositivePayoff.likelihood M).measurable n k)

theorem measurableSet_gridPosterior_deviation (hf : Measurable f) (ε : ℝ) (n : ℕ) :
    MeasurableSet {ω | ∃ k, ε ≤ |gridPosterior S f n ω k - posteriorMean M f|} := by
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun k => measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((measurable_gridPosterior S hf n k).sub_const _))

/-- A deterministic bound on the ratio uses positivity of all weights.
No lower bound uniform in the input stream is imposed on the denominator. -/
theorem abs_gridPosterior (bf : ∀ x, |f x| ≤ B)
    (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    |gridPosterior S f n ω k| ≤ B := by
  have hz := gridTotal_likelihood_pos S n ω k
  rw [gridPosterior, abs_div, abs_of_pos hz, div_le_iff₀ hz, mul_comm B, gridTotal,
    gridTotal, add_mul]
  apply (abs_add_le ..).trans
  apply add_le_add
  · rw [Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, abs_of_pos (eventWeight_succ_pos n i), abs_mul,
      abs_of_pos (M.likelihood_pos _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bf _) (M.likelihood_pos _).le)
      (eventWeight_succ_pos n i).le
  · rw [abs_mul, abs_of_pos (show 0 < remainingWeight n k from Real.exp_pos _), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [RefreshSchedule.liveMean, RefreshSchedule.liveMean, abs_div,
      abs_of_pos (by positivity : 0 < (n+2 : ℝ)), div_mul_eq_mul_div, Finset.sum_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, abs_of_pos (M.likelihood_pos _)]
    exact mul_le_mul_of_nonneg_left (bf _) (M.likelihood_pos _).le

/-- Each fixed accuracy has arbitrarily high polynomial decay, uniformly
over all finite indices on the same infinite run. -/
theorem gridPosterior_uniform_bound (hrev : S.Reversible) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ B) (hε : 0 < ε) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (runLaw M.toSamplerData n).real {ω | ∃ k, ε ≤
        |gridPosterior S f n ω k - posteriorMean M f|} ≤ C / Real.sqrt (population n)^p := by
  let g (x : Point d) := M.likelihood x * f x
  let a := ∫ x, g x ∂M.prior
  have hg : Measurable g := (PositivePayoff.likelihood M).measurable.mul hf
  have bg (x) : |g x| ≤ B := by
    unfold g
    rw [abs_mul, abs_of_pos (M.likelihood_pos x)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (M.likelihood_le_one x)).trans (bf x)
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hc : ContinuousAt (fun x : ℝ × ℝ => x.1 / x.2) (a,M.evidence) :=
    continuous_fst.continuousAt.div continuous_snd.continuousAt hz.ne'
  obtain ⟨δ,hδ,hr⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨C,hC,hg'⟩ := gridTotal_uniform_bound S hrev hg bg hδ p hp
  obtain ⟨D,hD,hz'⟩ := gridTotal_uniform_bound S hrev (PositivePayoff.likelihood M).measurable
    (PositivePayoff.likelihood M).bounded hδ p hp
  refine ⟨C + D, add_nonneg hC hD, fun n => ?_⟩
  rw [add_div]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (hg' n) (hz' n)))
  rintro ω ⟨k,hk⟩
  by_cases hx : δ ≤ |gridTotal S g n ω k - a|
  · exact Or.inl ⟨k,hx⟩
  refine Or.inr ⟨k,le_of_not_gt fun hy => hk.not_gt ?_⟩
  have hd : dist (gridTotal S g n ω k, gridTotal S M.likelihood n ω k) (a,M.evidence) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (lt_of_not_ge hx) hy
  have h := hr hd
  rw [Real.dist_eq] at h
  exact h

theorem gridPosterior_uniform_lln (hrev : S.Reversible) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ B) (hε : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ∃ k, ε ≤
      |gridPosterior S f n ω k - posteriorMean M f|}) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := gridPosterior_uniform_bound S hrev hf bf hε 1 (by decide)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  simp only [pow_one] at hC
  exact squeeze_zero (fun _ => measureReal_nonneg) hC
    ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop C)

end ParticleReview.Shrinking
