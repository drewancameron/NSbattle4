module

public import ParticleAdaptivePhysicalPath
public import ParticleAdaptiveBackwardScale
import ParticleHitCenter
import all ParticleAdaptiveCutScale

/-! # Physical bias, covariance and the fixed-level clock variance

The time arguments vary independently on the full closed interval. At a
fixed level b both physical log clocks recover the backward variance, before
any limit in the level or in the number of attempts. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling
open scoped Topology
namespace ParticleReview
variable {d a : ℕ} {M : Model d} {c C H b : ℝ}

/-- The reference centre is always the fluid centre at the observation time. -/
def PhysicalScaleLimits (M : Model d) (c C κ H : ℝ) (F : Fin a → PhysicalTest d)
    (X : (n : ℕ) → Noise M.toSamplerData n → ℝ → Fin a → ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ i,
    Real.sqrt (population n) *
      |(∫ ω, X n ω t i ∂runLaw M.toSamplerData n) - (F i).centre M t| < ε) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H, ∀ i j,
    |population n * covariance (fun ω => X n ω s i) (fun ω => X n ω t j)
      (runLaw M.toSamplerData n) - physicalCov M c C κ s (F i) t (F j)| < ε)

/-- A single time mesh for records, moving cuts, masses and clocks. -/
theorem physicalCentre_polygon_error (M : Model d) (F : Fin a → PhysicalTest d) (H : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ i,
      Real.sqrt (population n) *
        |polygon H (n+2) (fun u j => (F j).centre M u) t i - (F i).centre M t| < ε := by
  let K := fun i => 1 + 2 * (F i).basis.bounded.choose
  have hk (i) : 1 ≤ K i := le_add_of_nonneg_right
    (mul_nonneg (by norm_num) ((abs_nonneg _).trans ((F i).basis.bounded.choose_spec 0)))
  have hd (i) (u t : ClockInterval H) :
      dist ((F i).centre M u) ((F i).centre M t) ≤ K i * dist u t := by
    have h₁ := le_mul_of_one_le_left dist_nonneg (hk i) (b := dist u t)
    cases he : F i with
    | recordCut f =>
      apply (recordCutCentre_dist_le M (fun _ : Fin 1 => f) 0 u t).trans
      apply mul_le_mul_of_nonneg_right _ dist_nonneg
      rw [show K i = 1 + 2 * f.bounded.choose by simp [K,he,PhysicalTest.basis]]
      exact le_add_of_nonneg_left zero_le_one
    | mass h =>
      apply le_trans _ h₁
      rw [Subtype.dist_eq,Real.dist_eq,Real.dist_eq]
      exact r_lipschitz u.2.1 t.2.1
    | logClock h => exact h₁
  intro ε hε
  have hn : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [eventually_all.mpr fun i =>
    ((Real.tendsto_sqrt_atTop.comp hn).const_div_atTop (K i)).eventually_lt_const hε] with n hs t i
  have hN : 0 < population n := by unfold population; positivity
  have h : dist (polygon H (n+2) (fun u j => (F j).centre M u) t i) ((F i).centre M t) ≤
      K i * (1 / population n) := by
    apply dist_polygon_le_of_nearby (by omega)
    intro u hu
    exact (hd i u t).trans (mul_le_mul_of_nonneg_left (by simpa [population] using hu)
      (zero_le_one.trans (hk i)))
  rw [← Real.dist_eq]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
  apply lt_of_eq_of_lt _ (hs i)
  have hpos := Real.sqrt_pos.mpr hN
  simp only [Function.comp_apply]
  field_simp
  rw [Real.sq_sqrt hN.le,mul_comm]

namespace AdaptiveRule
variable (S : AdaptiveRule M) (κ : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)

theorem physicalPolygon_eq_scaled (F : Fin a → PhysicalTest d) (H : ℝ) :
    S.physicalPolygon F H = fun n ω t i => Real.sqrt (population n) *
      (polygon H (n+2) (S.physicalObservation F n ω) t i -
        polygon H (n+2) (fun u j => (F j).centre M u) t i) := by
  funext n ω t i
  unfold physicalPolygon physicalValue polygon
  split <;> ring

include hc hcC hS

theorem physical_bias_covariance (hH : 0 ≤ H) (F : Fin a → PhysicalTest d) :
    PhysicalScaleLimits M c C κ H F (S.physicalObservation F) := by
  obtain ⟨_,_,both⟩ := commonGaussianPhysicalPathLaw_with_moments M hc hcC κ hH F
  exact physical_scale_of_moments (M := M) (S.physicalObservation F)
    (fun _ t i => (F i).centre M t) (both S hS).rawMoments

/-- Here a clock entry interpolates the actual logged values at the knots. -/
theorem physicalPolygon_bias_covariance (hH : 0 ≤ H) (F : Fin a → PhysicalTest d) :
    PhysicalScaleLimits M c C κ H F
      (fun n ω => polygon H (n+2) (S.physicalObservation F n ω)) := by
  obtain ⟨_,_,both⟩ := commonGaussianPhysicalPathLaw_with_moments M hc hcC κ hH F
  have hp := (both S hS).polygonMoments
  rw [S.physicalPolygon_eq_scaled] at hp
  obtain ⟨hb,ht⟩ := physical_scale_of_moments (M := M)
    (fun n ω => polygon H (n+2) (S.physicalObservation F n ω))
    (fun n => polygon H (n+2) (fun u j => (F j).centre M u)) hp
  refine ⟨?_,ht⟩
  intro ε hε
  filter_upwards [hb _ (half_pos hε),physicalCentre_polygon_error M F H _ (half_pos hε)]
    with n hn hd t i
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (abs_sub_le _ (polygon H (n+2) (fun u j => (F j).centre M u) t i) _) (Real.sqrt_nonneg _)) ?_
  rw [mul_add]
  exact (add_lt_add (hn t i) (hd t i)).trans_eq (add_halves ε)

/-- The population limit is at each fixed b, for the current maximum or
the last revealed mass after exactly ⌊Nb⌋ replacements. -/
theorem logClock_variance (hb : 0 ≤ b) (h : CutoffKind) :
    Tendsto (fun n => population n * variance (fun ω => -Real.log (S.cutoffAt h n ω b))
      (runLaw M.toSamplerData n)) atTop
      (𝓝 (scaleClockVariance (fun u => gaussianSchedule M (oracleFit M c C κ u)) b)) := by
  let F : Fin 1 → PhysicalTest d := fun _ => .logClock h
  have hcov := (S.physical_bias_covariance κ hc hcC hS hb F).2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hcov ε hε] with n hn
  have hm : AEMeasurable (fun ω => -Real.log (S.cutoffAt h n ω b)) (runLaw M.toSamplerData n) :=
    (S.measurable_cutoffAt h n b).log.neg.aemeasurable
  rw [Real.dist_eq, ← covariance_self hm,
    ← oracleXiCov_strict_unit M c C κ hb]
  simpa only [F,physicalObservation,physicalCov,PhysicalTest.weight,one_mul,
    PhysicalTest.basis,RecordCutTest.unitCut,RecordCutTest.test,ite_true] using
    hn ⟨b,hb,le_rfl⟩ ⟨b,hb,le_rfl⟩ 0 0

end AdaptiveRule
end ParticleReview
