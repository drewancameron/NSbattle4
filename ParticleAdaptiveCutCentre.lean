module

public import ParticleAdaptiveCut
public import CenteredClassDrift
public import PolygonTimeModulus

/-! # Deterministic centring of the physical polygon after G5.69 -/

@[expose] public section
noncomputable section
open MeasureTheory Filter NestedSampling
namespace ParticleReview
variable {d a : ℕ} {H : ℝ}

def recordCutCentre (M : Model d) (F : Fin a → RecordCutTest d) (t : ℝ) (i : Fin a) : ℝ :=
  fluidRecordMean M t ((F i).test M t)

theorem recordCutCentre_dist_le (M : Model d) (F : Fin a → RecordCutTest d)
    (i : Fin a) (u t : ClockInterval H) :
    dist (recordCutCentre M F u i) (recordCutCentre M F t i) ≤
      2 * (F i).bounded.choose * dist u t := by
  wlog h : (u : ℝ) ≤ t generalizing u t
  · rw [dist_comm, dist_comm u t]
    exact this t u (le_of_not_ge h)
  have hb := (F i).bounded.choose_spec
  have hB := (abs_nonneg _).trans (hb 0)
  rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h),
    neg_sub, recordCutCentre, recordCutCentre, (F i).fluidMean, (F i).fluidMean]
  split
  · exact abs_fluidLiveMean_time_sub_le M u.2.1 h (F i).measurable hb
  · rw [abs_sub_comm]
    exact (abs_fluidRecordMean_time_sub_le M u.2.1 h (F i).measurable hb).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr h))

/-- The bound includes the final shortened mesh cell. -/
theorem recordCutCentre_polygon_bound (M : Model d) (F : Fin a → RecordCutTest d)
    (n : ℕ) (t : ClockInterval H) (i : Fin a) :
    Real.sqrt (population n) *
        |polygon H (n+2) (recordCutCentre M F) t i - recordCutCentre M F t i| ≤
      2 * (F i).bounded.choose / Real.sqrt (population n) := by
  have hN : 0 < population n := by unfold population; positivity
  have hB := (abs_nonneg _).trans ((F i).bounded.choose_spec 0)
  rw [← Real.dist_eq]
  have hdist : dist (polygon H (n+2) (recordCutCentre M F) t i) (recordCutCentre M F t i) ≤
      2 * (F i).bounded.choose * (1 / population n) := by
    apply dist_polygon_le_of_nearby (by omega)
    intro u hu
    apply (recordCutCentre_dist_le M F i u t).trans
    exact mul_le_mul_of_nonneg_left (by simpa [population] using hu) (by positivity)
  apply (mul_le_mul_of_nonneg_left hdist (Real.sqrt_nonneg _)).trans_eq
  have hs := Real.sqrt_pos.mpr hN
  field_simp
  nlinarith [Real.sq_sqrt hN.le]

/-- Interpolation of the deterministic centre can be dropped at fluctuation scale
uniformly over all observation times and the fixed finite list. -/
theorem recordCutCentre_polygon_error (M : Model d) (F : Fin a → RecordCutTest d) (_hH : 0 ≤ H) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ i,
      Real.sqrt (population n) *
        |polygon H (n+2) (recordCutCentre M F) t i - recordCutCentre M F t i| < ε := by
  intro ε hε
  have hn : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [eventually_all.mpr (fun i : Fin a =>
    ((Real.tendsto_sqrt_atTop.comp hn).const_div_atTop
      (2 * (F i).bounded.choose)).eventually_lt_const hε)] with n h
  exact fun t i => (recordCutCentre_polygon_bound M F n t i).trans_lt (h i)

end ParticleReview
