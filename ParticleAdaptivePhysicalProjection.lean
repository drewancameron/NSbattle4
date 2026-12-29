module

public import ParticleAdaptivePhysicalLaw
public import ParticleReportMatrix

/-! # Uniform approximation of the physical vector on one run

First use the raw moving cut for each physical entry. Then replace the
joint record vector by its polygon and multiply by the continuous weights.
The weights have absolute value at most one on the observation interval. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d a : ℕ} {M : Model d} {H c C : ℝ}
variable (S : AdaptiveRule M) (κ : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ) (F : Fin a → PhysicalTest d)

/-- The raw projected record is a record or cut unchanged, the negative
weighted unit cut for mass, and the unit cut for the log clock. -/
def physicalResidual (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (i : Fin a) : ℝ :=
  S.physicalValue F n ω t i -
    (F i).weight t * S.recordCutValue (fun j => (F j).basis) n ω t i

include hc hcC hS

theorem physicalResidual_comparison (hH : 0 ≤ H) (i : Fin a) :
    let X := fun n ω t => S.physicalResidual F n ω t i
    (∀ n, Measurable (supError H (X n))) ∧ UniformRowL2 M H X := by
  intro X
  cases he : F i with
  | recordCut f =>
    have hz : X = fun _ _ _ => 0 := by
      funext n ω t
      simp only [X,physicalResidual,physicalValue,physicalObservation,recordCutValue,he,
        PhysicalTest.basis,PhysicalTest.centre,PhysicalTest.weight,one_mul,centeredRecord,sub_self]
    rw [hz]
    let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
    have h0 (n : ℕ) : supError H (fun (_ : Noise M.toSamplerData n) _ => 0) =
        (fun _ => 0) := by funext ω; simp [supError]
    simp [UniformRowL2,RowL2,h0]
  | mass h =>
    have hx : X = S.massResidual h := by
      funext n ω t
      simp only [X,physicalResidual,physicalValue,physicalObservation,recordCutValue,he,
        PhysicalTest.basis,PhysicalTest.centre,PhysicalTest.weight,neg_mul,sub_neg_eq_add]
      rfl
    rw [hx]
    exact ⟨fun n => (S.massResidual_sup h n hH).1,S.massComparison κ hc hcC hS hH h⟩
  | logClock h =>
    have hx : X = S.clockResidual h := by
      funext n ω t
      simp only [X,physicalResidual,physicalValue,physicalObservation,recordCutValue,he,
        PhysicalTest.basis,PhysicalTest.centre,PhysicalTest.weight,one_mul]
      rfl
    rw [hx]
    exact ⟨fun n => (S.clockResidual_sup h n hH).1,S.logClockComparison κ hc hcC hS hH h⟩

/-- A single measurable bound for every time and every entry, including
an empty or repeated list. The approximating paths are continuous. -/
theorem physicalProjection_error (hH : 0 ≤ H) :
    let G := fun i => (F i).basis
    ∃ E : (n : ℕ) → Noise M.toSamplerData n → ℝ,
      (∀ n, Measurable (E n)) ∧ RowL2 M E ∧
      ∀ n ω (t : ClockInterval H),
        ‖S.physicalValue F n ω t - physicalProjection F (S.recordCutPolygonPath G H n ω) t‖ ≤
          E n ω := by
  intro G
  let A := fun i n => supError H (fun ω t => S.physicalResidual F n ω t i)
  let B := fun n ω => pathSup H (S.recordCutValue G n ω - S.recordCutPolygon G H n ω)
  have ha i := S.physicalResidual_comparison κ hc hcC hS F hH i
  have hu : RowL2 M (fun n ω => ∑ i, A i n ω) :=
    RowL2.sum Finset.univ (X := A) fun i => (ha i).2.2
  obtain ⟨hm,hb⟩ := S.recordCut_polygon_pathSup_error κ hc hcC hS G hH
  have hv : RowL2 M B := hb
  refine ⟨_,fun n => (Finset.measurable_sum _ fun i _ => (ha i).1 n).add (hm n),hu.add hv,?_⟩
  intro n ω t
  have hp (i) : 0 ≤ A i n ω := Real.iSup_nonneg fun _ => abs_nonneg _
  have hq : 0 ≤ B n ω := Real.iSup_nonneg fun _ => norm_nonneg _
  apply (pi_norm_le_iff_of_nonneg (add_nonneg (Finset.sum_nonneg fun i _ => hp i) hq)).mpr
  intro i
  let W := S.recordCutValue G n ω t
  let P := S.recordCutPolygonPath G H n ω t
  change |S.physicalValue F n ω t i - (F i).weight t * P i| ≤ _
  apply (abs_sub_le _ ((F i).weight t * W i) _).trans
  refine add_le_add ?_ ?_
  · have h : |S.physicalResidual F n ω t i| ≤ A i n ω := le_ciSup ((ha i).2.1 n ω) t
    exact h.trans (Finset.single_le_sum (f := fun k => A k n ω) (fun k _ => hp k) (Finset.mem_univ i))
  · rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((F i).abs_weight_le t.2.1)).trans
      ((norm_le_pi_norm (W-P) i).trans (S.recordCut_error_le G hH n ω t))

end ParticleReview.AdaptiveRule
