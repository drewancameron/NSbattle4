module

public import ParticleRawJointDefs
public import LiveJointProjection
import LiveIncomingCutoff
import GaussianEvidenceCovariance
import Mathlib.Probability.Moments.Covariance

/-! # Gaussian law of the raw record, moving-cut and live projection (G5.42, G5.57–59)

The continuous live projection acts on one path law for the selected record and
moving-cut list. Square integrability, the raw oracle covariance in both slots
and centred Gaussian evaluations all pass to the image law. The only input on
the initial constant-one cut is that it vanishes almost surely.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter ProbabilityTheory NestedSampling
open scoped Topology
namespace ParticleReview
variable {d m l a : ℕ} {H : ℝ}

private def baseSlot (idx : Fin l → Fin a) : Fin a ⊕ Fin l → Fin a := Sum.elim id idx

private def traceScalar (M : Model d) (F : Tests M m l) (s : ℝ) :
    Fin a ⊕ Fin l → ℝ := Sum.elim (fun _ => 0) (fun k => liveTraceCoeff M (F.base k) s)

/-- The live coordinate of any linear time/test field is its cut minus the
trace coefficient times the constant-one cut, including the value at zero. -/
private theorem projectField_live_slots (M : Model d) (F : Tests M m l)
    (i : Fin a → Fin m ⊕ Fin l) (idx : Fin l → Fin a) (hidx : ∀ j, i (idx j) = .inr j)
    (X : ℝ → (Point d → ℝ) → ℝ) (s : ClockInterval H) (c : Fin a ⊕ Fin l) :
    projectField M F X s (recordCutLiveCoord i c) =
      projectField M F X s (recordCutCoord (i (baseSlot idx c))) -
        traceScalar M F s c * projectField M F X s (recordCutCoord (i (idx F.oneIndex))) := by
  cases c with
  | inl j => simp [recordCutLiveCoord,baseSlot,traceScalar]
  | inr j =>
    rcases s.2.1.eq_or_lt with h | h
    · simp [recordCutLiveCoord,baseSlot,traceScalar,hidx,recordCutCoord,projectField,liveProjection,
        ← h,liveTraceCoeff,cutTest_r_zero]
    · simp [recordCutLiveCoord,baseSlot,traceScalar,hidx,recordCutCoord,projectField,liveProjection,
        h.ne',liveTraceCoeff,h,F.one_eq]

/-- Both slots of the raw oracle covariance are projected, each at its own time. -/
private theorem raw_live_slots_covariance (M : Model d) (κ : ℝ) (F : Tests M m l)
    (i : Fin a → Fin m ⊕ Fin l) (idx : Fin l → Fin a) (hidx : ∀ j, i (idx j) = .inr j)
    (s t : ClockInterval H) (x y : Fin a ⊕ Fin l) :
    let K := fun j k => rawJointCov M κ F s (recordCutCoord (i j)) t (recordCutCoord (i k))
    let b := baseSlot idx
    let o := idx F.oneIndex
    rawJointCov M κ F s (recordCutLiveCoord i x) t (recordCutLiveCoord i y) =
      (K (b x) (b y) - traceScalar M F t y * K (b x) o) -
        traceScalar M F s x * (K o (b y) - traceScalar M F t y * K o o) := by
  intro K b o
  have hz (j : Fin a) : rawJointCov M κ F s (recordCutCoord (i j)) t (recordCutLiveCoord i y) =
      K j (b y) - traceScalar M F t y * K j o := by
    cases hi : i j with
    | inl v =>
      simpa only [K,rawJointCov,hi,recordCutCoord,projectField,b,o] using
        projectField_live_slots M F i idx hidx (rawXiCov M κ s (F.record v)) t y
    | inr v =>
      simpa only [K,rawJointCov,hi,recordCutCoord,projectField,b,o] using
        projectField_live_slots M F i idx hidx (rawXiCov M κ s (cutTest M (r s) (F.base v))) t y
  have he := projectField_live_slots M F i idx hidx
    (fun u f => projectField M F (rawXiCov M κ u f) t (recordCutLiveCoord i y)) s x
  change rawJointCov M κ F s (recordCutLiveCoord i x) t (recordCutLiveCoord i y) =
      rawJointCov M κ F s (recordCutCoord (i (b x))) t (recordCutLiveCoord i y) -
        traceScalar M F s x * rawJointCov M κ F s (recordCutCoord (i o)) t (recordCutLiveCoord i y) at he
  rw [he,hz,hz]

private theorem projected_value (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (idx : Fin l → Fin a) (w : LimitPaths H (Fin a)) (hw : w ⟨0,le_rfl,hH⟩ (idx F.oneIndex) = 0)
    (t : ClockInterval H) (j : Fin a ⊕ Fin l) :
    recordCutLiveProjectionPath M F hH idx w t j =
      w t (baseSlot idx j) - traceScalar M F t j * w t (idx F.oneIndex) := by
  cases j with
  | inl j => simp [recordCutLiveProjectionPath,baseSlot,traceScalar]
  | inr j => exact liveProjectionPath_apply M F hH idx w hw t j

/-- The anchored projection is linearly bounded in the uniform norm on every
continuous path, with no condition on its initial value. -/
private theorem projection_norm_le (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (idx : Fin l → Fin a) : ∃ K : ℝ, ∀ w : LimitPaths H (Fin a),
      ‖recordCutLiveProjectionPath M F hH idx w‖ ≤ K * ‖w‖ := by
  choose B hB using F.bounded_base
  have hp (j) : 0 ≤ B j := (abs_nonneg _).trans (hB j 0)
  let K := 1 + 2 * ∑ j, B j
  have hK : 1 ≤ K := le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => hp j))
  refine ⟨K,fun w => ?_⟩
  have hn : 0 ≤ K * ‖w‖ := mul_nonneg (zero_le_one.trans hK) (norm_nonneg _)
  apply (ContinuousMap.norm_le _ hn).mpr
  intro t
  apply (pi_norm_le_iff_of_nonneg hn).mpr
  rintro (k|k)
  · change ‖w t k‖ ≤ _
    exact ((norm_le_pi_norm (w t) k).trans (w.norm_coe_le_norm t)).trans
      (le_mul_of_one_le_left (norm_nonneg _) hK)
  · have h := liveProjectionPath_dist_le M F hH idx w 0 k (hB k) t
    have hz : liveProjectionPath M F hH idx 0 t k = 0 := by simp [liveProjectionPath]
    rw [hz,dist_zero_right,dist_zero_right] at h
    change ‖liveProjectionPath M F hH idx w t k‖ ≤ _
    have hk := Finset.single_le_sum (f := B) (fun j _ => hp j) (Finset.mem_univ k)
    exact h.trans (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (norm_nonneg _))

/-- Transfer of G5.42 and G5.57–59 to the raw oracle covariance. The image of a
square-integrable law with centred Gaussian evaluations and covariance
`rawJointCov` on the selected records and cuts keeps all three properties after
adjoining every live leaf, with `rawJointCov` on `recordCutLiveCoord i`. -/
theorem raw_live_gaussian (M : Model d) (κ : ℝ) (F : Tests M m l) (hH : 0 ≤ H)
    (i : Fin a → Fin m ⊕ Fin l) (idx : Fin l → Fin a) (hidx : ∀ j, i (idx j) = .inr j)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (h₂ : MemLp id 2 Q.toMeasure)
    (hcov : ∀ s t : ClockInterval H, ∀ u v, covEntry Q.toMeasure pathValue s u t v =
      rawJointCov M κ F s (recordCutCoord (i u)) t (recordCutCoord (i v)))
    (hGauss : ∀ (k : ℕ) (t : Fin k → ClockInterval H) (j : Fin k → Fin a) (b : Fin k → ℝ),
      ∃ v : NNReal, Q.toMeasure.map (fun w => ∑ r, b r * w (t r) (j r)) = gaussianReal 0 v)
    (h0 : ∀ᵐ w ∂Q.toMeasure, w ⟨0,le_rfl,hH⟩ (idx F.oneIndex) = 0) :
    let ν := Q.map (recordCutLiveProjectionPath M F hH idx)
    MemLp id 2 ν.toMeasure ∧
    (∀ s t : ClockInterval H, ∀ u v, covEntry ν.toMeasure pathValue s u t v =
      rawJointCov M κ F s (recordCutLiveCoord i u) t (recordCutLiveCoord i v)) ∧
    ∀ (k : ℕ) (t : Fin k → ClockInterval H) (j : Fin k → Fin a ⊕ Fin l) (b : Fin k → ℝ),
      ∃ v : NNReal, ν.toMeasure.map (fun w => ∑ r, b r * w (t r) (j r)) = gaussianReal 0 v := by
  intro ν
  let g := recordCutLiveProjectionPath M F hH idx
  have hgc : Continuous g := continuous_recordCutLiveProjectionPath M F hH idx
  have hg : Measurable g := hgc.measurable
  have hν : ν.toMeasure = Q.toMeasure.map g := rfl
  have hme (v : ClockInterval H) (k : Fin a ⊕ Fin l) :
      Measurable (fun w : LimitPaths H (Fin a ⊕ Fin l) => w v k) :=
    (measurable_pi_apply k).comp (ContinuousMap.measurable_eval v)
  let o := idx F.oneIndex
  refine ⟨?_,?_,?_⟩
  · obtain ⟨K,hK⟩ := projection_norm_le M F hH idx
    rw [hν]
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hg.aemeasurable).mpr
      (h₂.of_le_mul (hgc.comp_aestronglyMeasurable h₂.aestronglyMeasurable)
        (Eventually.of_forall fun w => hK w))
  · intro s t x y
    let V (v : ClockInterval H) (k : Fin a) (w : LimitPaths H (Fin a)) := w v k
    let K (j k : Fin a) := rawJointCov M κ F s (recordCutCoord (i j)) t (recordCutCoord (i k))
    have hm (v : ClockInterval H) (k : Fin a) : MemLp (V v k) 2 Q.toMeasure :=
      h₂.continuousLinearMap_comp (pathCoordinateCLM v k)
    have hc (j k) : covariance (V s j) (V t k) Q.toMeasure = K j k :=
      (covariance_pathCoordinate_eq h₂ s t j k).trans (hcov s t j k)
    let U (v : ClockInterval H) (z : Fin a ⊕ Fin l) (w : LimitPaths H (Fin a)) :=
      V v (baseSlot idx z) w - traceScalar M F v z * V v o w
    have he (v : ClockInterval H) (z : Fin a ⊕ Fin l) :
        (fun w => g w v z) =ᵐ[Q.toMeasure] U v z := by
      filter_upwards [h0] with w hw
      exact projected_value M F hH idx w hw v z
    have hU v z : MemLp (U v z) 2 Q.toMeasure :=
      (hm v (baseSlot idx z)).sub ((hm v o).const_mul _)
    have hprod : (fun w => g w s x * g w t y) =ᵐ[Q.toMeasure] (fun w => U s x w * U t y w) :=
      (he s x).mul (he t y)
    simp only [covEntry,pathValue,dite_eq_left s.2,dite_eq_left t.2]
    rw [hν,
      integral_map (f := fun w : LimitPaths H (Fin a ⊕ Fin l) => w s x * w t y)
        hg.aemeasurable ((hme s x).mul (hme t y)).aestronglyMeasurable,
      integral_map (f := fun w : LimitPaths H (Fin a ⊕ Fin l) => w s x)
        hg.aemeasurable (hme s x).aestronglyMeasurable,
      integral_map (f := fun w : LimitPaths H (Fin a ⊕ Fin l) => w t y)
        hg.aemeasurable (hme t y).aestronglyMeasurable,
      integral_congr_ae hprod,integral_congr_ae (he s x),integral_congr_ae (he t y)]
    refine (covariance_eq_sub (hU s x) (hU t y)).symm.trans ?_
    rw [raw_live_slots_covariance M κ F i idx hidx]
    change covariance (fun w => V s (baseSlot idx x) w - traceScalar M F s x * V s o w)
      (fun w => V t (baseSlot idx y) w - traceScalar M F t y * V t o w) Q.toMeasure = _
    rw [covariance_fun_sub_fun_sub (hm s _) ((hm s o).const_mul _) (hm t _) ((hm t o).const_mul _)]
    simp only [covariance_const_mul_right,covariance_const_mul_left,hc]
    dsimp only [K,o]
    ring
  · intro k t j b
    let J r := baseSlot idx (j r)
    let c r := traceScalar M F (t r) (j r)
    let T : Fin (k+k) → ClockInterval H := Fin.addCases t t
    let L : Fin (k+k) → Fin a := Fin.addCases J (fun _ => o)
    let d' : Fin (k+k) → ℝ := Fin.addCases b (fun r => -(b r*c r))
    obtain ⟨v,hv⟩ := hGauss (k+k) T L d'
    refine ⟨v,?_⟩
    have hsum : Measurable (fun w : LimitPaths H (Fin a ⊕ Fin l) => ∑ r, b r * w (t r) (j r)) :=
      Finset.measurable_sum _ fun r _ => (hme (t r) (j r)).const_mul _
    rw [hν,Measure.map_map hsum hg,← hv]
    apply Measure.map_congr
    filter_upwards [h0] with w hw
    simp only [Function.comp_apply,L,T,d',Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    change b r * recordCutLiveProjectionPath M F hH idx w (t r) (j r) = _
    rw [projected_value M F hH idx w hw]
    dsimp only [J,c,o]
    ring

end ParticleReview
