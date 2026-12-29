module

public import ParticleBandDiscount
public import ParticleBandRelative

/-! # Recovering the stopped deficit from the damped prefix

A deterministic level equivalent to the crossing rank can be normalized
by the same band width. The approximation first fixes the prefix in sweeps
and only then takes the population limit. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (x : Point d) {δ t a : ℕ → ℝ}

private theorem compare_discount {α s b u v ε B : ℝ}
    (hs : 0 < s) (hB : 0 < B) (hα : |1 - α| < ε / 2 / B)
    (hl : |u - v| < ε / 2 * s) (hb : |v - b| < B * s) :
    |(b-u)/s - α * ((b-v)/s)| < ε := by
  have h₁ : |(b-u)/s - (b-v)/s| < ε/2 := by
    rw [← sub_div,sub_sub_sub_cancel_left,abs_div,abs_of_pos hs,div_lt_iff₀ hs,abs_sub_comm]
    exact hl
  have h₂ : |(b-v)/s - α * ((b-v)/s)| < ε/2 := by
    rw [← one_sub_mul,abs_mul]
    have hh : |(b-v)/s| < B := by
      rw [abs_div,abs_of_pos hs,div_lt_iff₀ hs,abs_sub_comm]
      exact hb
    exact (mul_le_mul_of_nonneg_left hh.le (abs_nonneg _)).trans_lt ((lt_div_iff₀ hB).mp hα)
  exact (abs_sub_le _ ((b-v)/s) _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves ε))

variable (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hδ hd hbig ht

theorem band_discounted_close (ha : Tendsto (fun n => a n / r (t n)) atTop (𝓝 1))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | ε ≤
        |(a n - gridTotal (.gaussian M) (rankMark M (a n)) n ω
          (stopIndex M.toSamplerData n ω (δ n))) / bandWidth n (t n) -
          bandDiscounted M x J (a n) n ω|} ≤ ε := by
  obtain ⟨B,hB,h⟩ := band_total M hδ hd hbig ht (half_pos he)
  filter_upwards [band_normalization M x ha (div_pos (half_pos he) hB),
    band_stop_increment M hδ hd hbig ht ha (half_pos he) (half_pos he)] with J hn hJ
  filter_upwards [hJ,hn,h,band_relative_level ha] with n hl hα hb h₀
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    ((add_le_add hl (hb _ h₀)).trans_eq (add_halves ε)))
  intro ω hω
  refine or_iff_not_imp_left.mpr fun h' => ?_
  simp only [mem_ofPred_eq] at hω h' ⊢
  rw [bandDiscounted,band_normalization_eq M x J n (t n) _ h₀.1] at hω
  exact ⟨completed n J,le_of_not_gt fun hg => hω.not_gt
    (compare_discount (bandWidth_pos ..) hB hα (lt_of_not_ge h') hg)⟩

theorem band_deficit_of_prefix (ha : Tendsto (fun n => a n / r (t n)) atTop (𝓝 1))
    (h : ∀ J, TendstoInDistribution (fun n => bandDiscounted M x J (a n) n) atTop id
      (runLaw M.toSamplerData) (gaussianReal 0 (bandVariance M x J).toNNReal)) :
    TendstoInDistribution (fun n ω =>
      (a n - gridTotal (.gaussian M) (rankMark M (a n)) n ω
        (stopIndex M.toSamplerData n ω (δ n))) / bandWidth n (t n))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 (rareCoefficient M x).toNNReal) := by
  refine band_gaussian_transfer ?_ (fun _ _ => bandDiscounted_measurable ..)
    (fun _ => band_discounted_close M x hδ hd hbig ht ha) h
    (fun _ => (bandVariance_pos ..).le) (band_variance_limit M x)
  intro n
  have hm := measurable_from_prod_countable_left
    (f := fun z : Noise M.toSamplerData n × ℕ =>
      gridTotal (.gaussian M) (rankMark M (a n)) n z.1 z.2)
    (measurable_gridTotal (.gaussian M) (rankMark_measurable M _) n)
  exact ((hm.comp (measurable_id.prodMk (measurable_stopIndex M.toSamplerData n (δ n)))).const_sub
    _).div_const _

end ParticleReview.Shrinking
