module

public import ParticleBandStrip
public import ParticleFineEvidence
import all ParticleFineEvidence

/-! # A fixed prefix approximates strict clearance inside the band

At a fixed offset the strict lower event of the physical maximum is a
weak lower event of the moving rank test plus the assigned weight error.
If the scaled test has a nondegenerate centered Gaussian limit at the
strict hit and differs from its value at a fixed integer time by a
small amount on the band scale, the clearance event is approximated in
probability by an event in the deletion history at that time. Both the
Gaussian limit and the tail comparison are hypotheses here. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
open scoped NNReal symmDiff
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {x : Point d}

/-- The clearance event at offset `D` satisfies `FinePrefix` whenever the
moving rank test at that offset has a centered Gaussian limit of positive
variance and the change after a sufficiently long fixed prefix is negligible
on the band scale. -/
theorem band_clear_prefix (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (D : ℝ) {v : ℝ} (hv : 0 < v)
    (h : TendstoInDistribution (fun n ω =>
      (r (t n) + D * bandWidth n (t n) -
        gridTotal (.gaussian M) (rankMark M (r (t n) + D * bandWidth n (t n))) n ω
          (stopIndex M.toSamplerData n ω (δ n))) / bandWidth n (t n))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 v.toNNReal))
    (htail : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ J : ℕ, ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | ε * bandWidth n (t n) ≤
        |gridTotal (.gaussian M) (rankMark M (r (t n) + D * bandWidth n (t n))) n ω
            (stopIndex M.toSamplerData n ω (δ n)) -
          gridTotal (.gaussian M) (rankMark M (r (t n) + D * bandWidth n (t n))) n ω
            (completed n J)|} ≤ η) :
    FinePrefix M (fun n => {ω | currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) <
      r (t n) + D * bandWidth n (t n)}) := by
  intro η hη
  let S := RefreshSchedule.gaussian M
  let ν := gaussianReal 0 v.toNNReal
  let a := fun n => r (t n) + D * bandWidth n (t n)
  let K := fun n ω => stopIndex M.toSamplerData n ω (δ n)
  let G := fun n ω k => gridTotal S (rankMark M (a n)) n ω k
  let X := fun n ω => (a n - G n ω (K n ω)) / bandWidth n (t n)
  have hX (n) : Measurable (X n) := by
    have hm := measurable_from_prod_countable_left
      (f := fun p : Noise M.toSamplerData n × ℕ => gridTotal S (rankMark M (a n)) n p.1 p.2)
      (measurable_gridTotal S (rankMark_measurable M (a n)) n)
    have he := hm.comp (measurable_id.prodMk (measurable_stopIndex M.toSamplerData n (δ n)))
    exact (he.const_sub (a n)).div_const (bandWidth n (t n))
  have hv' : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  -- The distribution function of the test converges at every level.
  have hcdf (b : ℝ) : Tendsto (fun n => (runLaw M.toSamplerData n).real (X n ⁻¹' Iio b)) atTop
      (𝓝 (ν.real (Iio b))) := by
    have hb : (ν.map id) (frontier (Iio b)) = 0 := by
      rw [Measure.map_id, frontier_Iio]
      have : NullSingletonClass ν := nullSingletonClass_gaussianReal hv'
      exact measure_singleton _
    have hp := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto hb
    change Tendsto (fun n => (runLaw M.toSamplerData n).map (X n) (Iio b)) atTop
      (𝓝 ((ν.map id) (Iio b))) at hp
    rw [Measure.map_id] at hp
    apply ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hp).congr
    intro n
    rw [Function.comp_apply, Measure.map_apply (hX n) measurableSet_Iio]
    rfl
  -- A window whose limiting Gaussian mass is below a quarter of the accuracy.
  let C := (Real.sqrt (2 * Real.pi * v.toNNReal))⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr (Real.sqrt_nonneg _)
  let θ := η / (12 * (C + 1))
  have hθ : 0 < θ := div_pos hη (by positivity)
  have hCθ : C * (3 * θ) ≤ η / 4 := by
    have h1 : (C + 1) * θ = η / 12 := by
      unfold θ
      field_simp
    have h2 : C * (3 * θ) = 3 * ((C + 1) * θ) - 3 * θ := by ring
    rw [h2, h1]
    linarith only [hθ]
  have hac : D - θ ≤ D + 2 * θ := by linarith only [hθ]
  have hwin : ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real (X n ⁻¹' Ico (D - θ) (D + 2 * θ)) < η / 2 := by
    have hgap := gaussian_increment hv' hac
    have hlt : ν.real (Iio (D + 2 * θ)) - ν.real (Iio (D - θ)) < η / 2 := by
      have h2 : C * (D + 2 * θ - (D - θ)) = C * (3 * θ) := by ring
      change _ ≤ C * (D + 2 * θ - (D - θ)) at hgap
      rw [h2] at hgap
      linarith only [hgap, hCθ, hη]
    filter_upwards [((hcdf (D + 2 * θ)).sub (hcdf (D - θ))).eventually_lt_const hlt] with n hn
    have hdj : Disjoint (X n ⁻¹' Iio (D - θ)) (X n ⁻¹' Ico (D - θ) (D + 2 * θ)) :=
      (Set.disjoint_left.mpr fun y hy hy' => not_lt.mpr hy'.1 hy).preimage _
    have hu := measureReal_union (μ := runLaw M.toSamplerData n) hdj (hX n measurableSet_Ico)
    rw [← preimage_union, Iio_union_Ico_eq_Iio hac] at hu
    linarith only [hu, hn]
  obtain ⟨J, hJ⟩ := htail θ (η / 4) hθ (by positivity)
  have hY := band_weight_all M hδ hd ht hθ
  refine ⟨J, fun n => {ω | (a n - G n ω (completed n J)) / bandWidth n (t n) ≤ D},
    fun n => ?_, ?_⟩
  · have hm : Measurable[deletionSigma M.toSamplerData n (completed n J)]
        (fun ω => G n ω (completed n J)) :=
      measurable_totalAt_deletion S (J : ℝ) (rankMark_measurable M (a n)) n
    exact ((hm.const_sub _).div_const _) measurableSet_Iic
  filter_upwards [hJ, hY.eventually_lt_const (show (0:ℝ) < η / 4 by positivity), hwin]
    with n h1 h2 h3
  refine (measureReal_mono ?_).trans (((measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add h1 h2.le)) h3.le)).trans_eq (by ring))
  intro ω hω
  by_contra hn
  rw [mem_union, mem_union, not_or, not_or] at hn
  obtain ⟨⟨hA, hB⟩, hW⟩ := hn
  have hw := bandWidth_pos n (t n)
  have hA' : |G n ω (K n ω) - G n ω (completed n J)| < θ * bandWidth n (t n) :=
    lt_of_not_ge hA
  have hB' : |remainingWeight n (K n ω) - r (t n)| < θ * bandWidth n (t n) :=
    lt_of_not_ge hB
  have hW' : ¬ (D - θ ≤ X n ω ∧ X n ω < D + 2 * θ) := hW
  have hE : currentMass M n ω (K n ω) < a n ↔
      X n ω + (remainingWeight n (K n ω) - r (t n)) / bandWidth n (t n) ≤ D := by
    refine Iff.trans ?_ (band_cutoff_iff M n ω (K n ω) (t n) D)
    rw [div_lt_iff₀ hw, sub_lt_iff_lt_add']
  have hx : |X n ω - (a n - G n ω (completed n J)) / bandWidth n (t n)| < θ := by
    rw [show X n ω - (a n - G n ω (completed n J)) / bandWidth n (t n) =
      (G n ω (completed n J) - G n ω (K n ω)) / bandWidth n (t n) by
        simp only [X]
        ring, abs_div, abs_of_pos hw, div_lt_iff₀ hw, abs_sub_comm]
    exact hA'
  have hy : |(remainingWeight n (K n ω) - r (t n)) / bandWidth n (t n)| < θ := by
    rw [abs_div, abs_of_pos hw, div_lt_iff₀ hw]
    exact hB'
  rw [abs_lt] at hx hy
  apply hW'
  rcases hω with ⟨hF, hnE⟩ | ⟨hE', hnF⟩
  · have hF' : (a n - G n ω (completed n J)) / bandWidth n (t n) ≤ D := hF
    have hnE' := lt_of_not_ge (mt hE.mpr hnE)
    constructor <;> linarith only [hF', hnE', hx.1, hx.2, hy.1, hy.2, hθ]
  · have hE'' := hE.mp hE'
    have hnF' : D < (a n - G n ω (completed n J)) / bandWidth n (t n) := lt_of_not_ge hnF
    constructor <;> linarith only [hE'', hnF', hx.1, hx.2, hy.1, hy.2, hθ]

end ParticleReview.Shrinking
