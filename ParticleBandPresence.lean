module

public import ParticleBandAvoidJoint
public import ParticleBandCompare
import Mathlib.Probability.CDF
import CutoffDynamics

/-! # Likely presence for arbitrary moving Borel sets above the mesh

The budget must diverge below every fixed offset. Necessity uses
the joint probability of a small cutoff and a historical miss. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {x : Point d}

/-- A finite offset has a strictly positive limiting lower-tail probability. -/
theorem band_gaussian_Iio_pos (x : Point d) (D : ℝ) :
    0 < (gaussianReal 0 (rareCoefficient M x).toNNReal).real (Iio D) := by
  refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
  have hv := gaussianReal_absolutelyContinuous' 0
    (toNNReal_pos.mpr (rareCoefficient_mem_Ioo M x).1).ne' h
  simp only [Real.volume_Iio, ENNReal.top_ne_zero] at hv

/-- When the maximum is strictly below the offset, historical avoidance
of the truncated target excludes any live member of the original set. -/
theorem band_avoid_below_le (δ t : ℕ → ℝ) (n : ℕ) (A : Set (Point d)) (D : ℝ) :
    (runLaw M.toSamplerData n).real ({ω | bandMax M δ t n ω < D} ∩ {ω | ω ∈
      occupancyMissed M (A ∩ {y | M.mass y < r (t n) + D * bandWidth n (t n)})
        n (stopIndex M.toSamplerData n ω (δ n))}) ≤ bandAbsent M δ n A := by
  refine measureReal_mono ?_
  intro ω h i hi
  exact h.2 _ le_rfl i ⟨hi, (mass_live_le_currentMass M n ω _ i).trans_lt
    ((bandMax_lt_iff M δ t n ω D).mp h.1)⟩

variable (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
  {A : ℕ → Set (Point d)}

include hx hδ hd hbig ht

/-- Sharp criterion for presence at the first strict hit, with no
regularity, location or boundary budget assumption on the sets. -/
theorem gaussian_band_presence (hA : ∀ n, MeasurableSet (A n)) :
    ModePresent M δ A ↔ ∀ D : ℝ,
      ModeLarge M δ (bandSet M A (fun n => r (t n) + D * bandWidth n (t n))) := by
  let ν := gaussianReal 0 (rareCoefficient M x).toNNReal
  let a := fun (D : ℝ) n => r (t n) + D * bandWidth n (t n)
  have hs (D : ℝ) : ∀ᶠ n in atTop, ∀ y ∈ bandSet M A (a D) n, M.mass y < 2*r (t n) :=
    (band_relative_level (band_offset_ratio M hδ hd hbig ht D)).mono fun _ h _ hy =>
      lt_of_lt_of_le hy.2 h.2
  change Tendsto (fun n => bandAbsent M δ n (A n)) atTop (𝓝 0) ↔ _
  constructor
  · intro hp D
    refine tendsto_atTop.2 fun B => ?_
    let c := exp (-(fineRate M x * B)) * ν.real (Iio D)
    have hc : 0 < c := mul_pos (exp_pos _) (band_gaussian_Iio_pos M x D)
    filter_upwards [hp.eventually_lt_const (half_pos hc), hs D,
      gaussian_band_avoid_joint M hx hδ hd hbig ht D (half_pos hc)] with n hn hsup hj
    change B ≤ bandBudget M δ n (bandSet M A (a D) n)
    by_contra! h
    have hb : c ≤ exp (-(fineRate M x * bandBudget M δ n (bandSet M A (a D) n))) *
        ν.real (Iio D) :=
      mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left h.le (fineRate_pos M x).le))) measureReal_nonneg
    have hl := (abs_lt.mp (hj _ (measurable_bandSet M hA (a D) n) hsup)).1
    have hu := (band_avoid_below_le M δ t n (A n) D).trans_lt hn
    unfold ν a bandSet at hb hl
    linarith only [hb, hl, hu]
  · intro h
    rw [Metric.tendsto_nhds]
    intro ε he
    obtain ⟨D,hD⟩ := ((tendsto_cdf_atBot ν).eventually_lt_const he).exists
    have hlt : ν.real (Iio D) < ε := by
      rw [cdf_eq_real] at hD
      exact lt_of_le_of_lt (measureReal_mono Iio_subset_Iic_self) hD
    have hh := (band_large M hδ hd hbig ht (measurable_bandSet M hA (a D)) (hs D) (h D)).add
      (gaussian_band_cdf M hx hδ hd hbig ht D)
    rw [zero_add] at hh
    filter_upwards [hh.eventually_lt_const hlt] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ bandAbsent M δ n (A n) from
      measureReal_nonneg)]
    simp only [bandMax_lt_iff] at hn
    exact (band_compare M δ n (A n) (a D n) (a D n)).2.trans_lt hn

end ParticleReview.Shrinking
