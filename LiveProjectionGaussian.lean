module

public import LiveJointProjection
public import LiveIncomingCutoff

/-! # Gaussian law of the joint record, moving-cut and live projection (G5.42, G5.57–59) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter ProbabilityTheory
open scoped Topology
namespace NestedSampling
variable {d m l a p : ℕ} {H : ℝ}

private def baseSlot (idx : Fin l → Fin a) : Fin a ⊕ Fin l → Fin a := Sum.elim id idx

private def traceScalar (M : Model d) (F : Tests M m l) (s : ℝ) :
    Fin a ⊕ Fin l → ℝ := Sum.elim (fun _ => 0) (fun k => liveTraceCoeff M (F.base k) s)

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

private theorem live_slots_covariance (M : Model d) (F : Tests M m l)
    (i : Fin a → Fin m ⊕ Fin l) (idx : Fin l → Fin a) (hidx : ∀ j, i (idx j) = .inr j)
    (s t : ClockInterval H) (x y : Fin a ⊕ Fin l) :
    let K := fun j k => limitCov M F s (recordCutCoord (i j)) t (recordCutCoord (i k))
    let b := baseSlot idx
    let o := idx F.oneIndex
    limitCov M F s (recordCutLiveCoord i x) t (recordCutLiveCoord i y) =
      (K (b x) (b y) - traceScalar M F t y * K (b x) o) -
        traceScalar M F s x * (K o (b y) - traceScalar M F t y * K o o) := by
  intro K b o
  have hz (j : Fin a) : limitCov M F s (recordCutCoord (i j)) t (recordCutLiveCoord i y) =
      K j (b y) - traceScalar M F t y * K j o := by
    cases hi : i j with
    | inl v =>
      simpa only [K,limitCov,hi,recordCutCoord,projectField,b,o] using
        projectField_live_slots M F i idx hidx (xiCov M s (F.record v)) t y
    | inr v =>
      simpa only [K,limitCov,hi,recordCutCoord,projectField,b,o] using
        projectField_live_slots M F i idx hidx (xiCov M s (cutTest M (r s) (F.base v))) t y
  have he := projectField_live_slots M F i idx hidx
    (fun u f => projectField M F (xiCov M u f) t (recordCutLiveCoord i y)) s x
  change limitCov M F s (recordCutLiveCoord i x) t (recordCutLiveCoord i y) =
      limitCov M F s (recordCutCoord (i (b x))) t (recordCutLiveCoord i y) -
        traceScalar M F s x * limitCov M F s (recordCutCoord (i o)) t (recordCutLiveCoord i y) at he
  rw [he,hz,hz]

private theorem projected_value (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (idx : Fin l → Fin a) (w : LimitPaths H (Fin a)) (hw : w ⟨0,le_rfl,hH⟩ (idx F.oneIndex) = 0)
    (t : ClockInterval H) (j : Fin a ⊕ Fin l) :
    recordCutLiveProjectionPath M F hH idx w t j =
      w t (baseSlot idx j) - traceScalar M F t j * w t (idx F.oneIndex) := by
  cases j with
  | inl j => simp [recordCutLiveProjectionPath,baseSlot,traceScalar]
  | inr j => exact liveProjectionPath_apply M F hH idx w hw t j

variable (M : Model d) (F : Tests M m l) (hH : 0 ≤ H) (i : Fin a → Fin m ⊕ Fin l)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (hQ : ∀ (k : ℕ) (t : Fin k → ClockInterval H) (j : Fin k → Fin a),
      (Q.map (pathEvaluation t j)).toMeasure =
        multivariateGaussian 0 (recordCutCovMatrix M F t (i ∘ j)))
    (idx : Fin l → Fin a) (hidx : ∀ j, i (idx j) = .inr j)

include hQ hidx in
/-- Under the selected Gaussian law the initial constant-one moving cut is
zero, even when other selected coordinates coincide with it. -/
theorem recordCut_initial_one_ae :
    ∀ᵐ w ∂Q.toMeasure, w ⟨0,le_rfl,hH⟩ (idx F.oneIndex) = 0 := by
  let t : ClockInterval H := ⟨0,le_rfl,hH⟩
  let j := idx F.oneIndex
  have h := (gaussian_linear_of_recordCut_evaluations M F i Q hQ
    (fun _ : Fin 1 => t) (fun _ => j) (fun _ => 1)).2
  have he : limitCov M F t (recordCutCoord (i j)) t (recordCutCoord (i j)) = 0 := by
    simp [j,t,hidx,limitCov,projectField,recordCutCoord,F.one_eq,cutTest_r_zero,xiCov,
      backward_eq_of_le M (le_refl (0:ℝ)),testCov]
  simp only [Fin.sum_univ_one,one_mul,he,Real.toNNReal_zero,gaussianReal_zero_var] at h
  have hm : Measurable (fun w : LimitPaths H (Fin a) => w t j) :=
    (show Continuous (fun w : LimitPaths H (Fin a) => w t j) from
      (continuous_apply j).comp (continuous_eval_const t)).measurable
  apply ae_of_ae_map (μ := Q.toMeasure) (p := fun y : ℝ => y = 0) hm.aemeasurable
  rw [h]
  simp

include hQ hidx in
/-- Every finite linear combination of the original record/cut evaluations
and their live projections is a centered normal with the challenge variance. -/
theorem gaussian_linear_of_liveProjection_evaluations
    (t : Fin p → ClockInterval H) (j : Fin p → Fin a ⊕ Fin l) (b : Fin p → ℝ) :
    let q := ∑ r, ∑ s, b r * b s *
      limitCov M F (t r) (recordCutLiveCoord i (j r)) (t s) (recordCutLiveCoord i (j s))
    0 ≤ q ∧ Q.toMeasure.map (fun w => ∑ r, b r * recordCutLiveProjectionPath M F hH idx w (t r) (j r)) =
      gaussianReal 0 q.toNNReal := by
  intro q
  let o := idx F.oneIndex
  let J r := baseSlot idx (j r)
  let c r := traceScalar M F (t r) (j r)
  let T : Fin (p+p) → ClockInterval H := Fin.addCases t t
  let L : Fin (p+p) → Fin a := Fin.addCases J (fun _ => o)
  let d' : Fin (p+p) → ℝ := Fin.addCases b (fun r => -(b r*c r))
  have h := gaussian_linear_of_recordCut_evaluations M F i Q hQ T L d'
  let S := fun r s => limitCov M F (T r) (recordCutCoord (i (L r))) (T s) (recordCutCoord (i (L s)))
  have hvar : (∑ r, ∑ s, d' r * d' s * S r s) = q := by
    simp only [S,T,L,d',Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right]
    unfold q
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [live_slots_covariance M F i idx hidx]
    dsimp only [o,J,c]
    ring
  change 0 ≤ ∑ r, ∑ s, d' r * d' s * S r s ∧
    Q.toMeasure.map (fun w => ∑ r, d' r * w (T r) (L r)) =
    gaussianReal 0 (∑ r, ∑ s, d' r * d' s * S r s).toNNReal at h
  rw [hvar] at h
  refine ⟨h.1, Eq.trans (Measure.map_congr ?_) h.2⟩
  filter_upwards [recordCut_initial_one_ae M F hH i Q hQ idx hidx] with w hw
  simp only [L,T,d',Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [projected_value M F hH idx w hw]
  dsimp only [J,c,o]
  ring

include hQ hidx in
/-- Both projections act on the same path law, so all live/source and live/live
cross-covariances have the prescribed pair of time arguments. -/
theorem covEntry_of_liveProjection_evaluations
    (s t : ClockInterval H) (x y : Fin a ⊕ Fin l) :
    covEntry Q.toMeasure (fun w => pathValue (recordCutLiveProjectionPath M F hH idx w)) s x t y =
      limitCov M F s (recordCutLiveCoord i x) t (recordCutLiveCoord i y) := by
  let V (v : ClockInterval H) (k : Fin a) (w : LimitPaths H (Fin a)) := w v k
  let o := idx F.oneIndex
  let K (j k : Fin a) := limitCov M F s (recordCutCoord (i j)) t (recordCutCoord (i k))
  have hm (v : ClockInterval H) (k : Fin a) : MemLp (V v k) 2 Q.toMeasure := by
    let T := fun _ : Fin 1 => v
    let J := fun _ : Fin 1 => k
    have he : Q.toMeasure.map (pathEvaluation T J) =
        multivariateGaussian 0 (recordCutCovMatrix M F T (i ∘ J)) := hQ 1 T J
    have h := IsGaussian.memLp_dual (multivariateGaussian 0 (recordCutCovMatrix M F T (i ∘ J)))
      (EuclideanSpace.proj (0 : Fin 1)) 2 (by norm_num)
    rw [← he] at h
    exact h.comp_of_map (continuous_pathEvaluation T J).measurable.aemeasurable
  have hcov (j k) : covariance (V s j) (V t k) Q.toMeasure = K j k := by
    have h := covEntry_of_recordCut_evaluations M F i Q hQ s t j k
    simp only [covEntry,pathValue,dite_eq_left s.2,dite_eq_left t.2] at h
    exact (covariance_eq_sub (hm s j) (hm t k)).trans h
  let U (v : ClockInterval H) (z : Fin a ⊕ Fin l) (w : LimitPaths H (Fin a)) :=
    V v (baseSlot idx z) w - traceScalar M F v z * V v o w
  have he (v : ClockInterval H) (z : Fin a ⊕ Fin l) :
      (fun w => pathValue (recordCutLiveProjectionPath M F hH idx w) v z) =ᵐ[Q.toMeasure] U v z := by
    filter_upwards [recordCut_initial_one_ae M F hH i Q hQ idx hidx] with w hw
    simpa only [pathValue,dite_eq_left v.2] using projected_value M F hH idx w hw v z
  have hU v z : MemLp (U v z) 2 Q.toMeasure := (hm v (baseSlot idx z)).sub ((hm v o).const_mul _)
  have hprod : (fun w => pathValue (recordCutLiveProjectionPath M F hH idx w) s x *
      pathValue (recordCutLiveProjectionPath M F hH idx w) t y) =ᵐ[Q.toMeasure]
      (fun w => U s x w * U t y w) := (he s x).mul (he t y)
  rw [covEntry, integral_congr_ae hprod, integral_congr_ae (he s x), integral_congr_ae (he t y)]
  refine (covariance_eq_sub (hU s x) (hU t y)).symm.trans ?_
  rw [live_slots_covariance M F i idx hidx]
  unfold U
  rw [covariance_fun_sub_fun_sub (hm s _) ((hm s o).const_mul _) (hm t _) ((hm t o).const_mul _)]
  simp only [covariance_const_mul_right,covariance_const_mul_left,hcov]
  dsimp only [K,o]
  ring

end NestedSampling
