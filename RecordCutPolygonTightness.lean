module

public import MovingCutModulusLimit
public import PolygonModulusLimit
public import AsymptoticPathTightness
public import FixedRecordPathCLT

/-! # Tightness and terminal comparison for the challenge record and cut polygons (G5.31–32) -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ}

private theorem record_props (M : Model d) (F : Tests M m l) (j : Fin m) :
    Measurable (F.record j) ∧ ∃ B : ℝ, ∀ x, |F.record j x| ≤ B :=
  physicalWordSpan_measurable_bound M (fun i => (F.continuous_base i).measurable) F.bounded_base (F.record_span j)

theorem measurable_recordCutValue (M : Model d) (F : Tests M m l) (n : ℕ) (t : ℝ) (i : Fin m ⊕ Fin l) :
    Measurable (fun ω => fluctuation M F n ω t (recordCutCoord i)) := by
  simp_rw [fluctuation_recordCut_eq_centeredRecord]
  apply measurable_centeredRecord_param M n measurable_id measurable_const
  apply Measurable.comp _ measurable_snd
  cases i with
  | inl j => exact (record_props M F j).1
  | inr j => exact (movingCut_test_bound M (F.continuous_base j).measurable (F.bounded_base j).choose_spec _).1

theorem recordCut_raw_bound (M : Model d) (F : Tests M m l) (n : ℕ) (H : ℝ) (i : Fin m ⊕ Fin l) :
    ∃ B : ℝ, ∀ ω (t : ClockInterval H), |fluctuation M F n ω t (recordCutCoord i)| ≤ B := by
  simp_rw [fluctuation_recordCut_eq_centeredRecord]
  cases i with
  | inl j =>
    obtain ⟨hf,B,hb⟩ := record_props M F j
    refine ⟨2 * Real.sqrt (population n) * (1+H) * B, fun ω t => ?_⟩
    apply (abs_centeredRecord_le M n ω t.2.1 hf hb).trans
    have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
    gcongr
    exact t.2.2
  | inr j =>
    exact ⟨_,fun ω t => movingCutRecord_bound M n (F.continuous_base j).measurable
      (F.bounded_base j).choose_spec ω t (r t)⟩

theorem continuousWithinAt_recordCutValue (M : Model d) (F : Tests M m l) (n : ℕ)
    (ω : Noise M.toSamplerData n) (i : Fin m ⊕ Fin l) (t : ℝ) (ht : 0 ≤ t) :
    ContinuousWithinAt (fun s => fluctuation M F n ω s (recordCutCoord i)) (Ici t) t := by
  simp_rw [fluctuation_recordCut_eq_centeredRecord]
  cases i with
  | inl j =>
    obtain ⟨hf,B,hb⟩ := record_props M F j
    have hu : t < t + 1 := by linarith
    have hc : ContinuousOn (fun s => centeredRecord M n ω s (F.record j)) (Icc 0 (t+1)) :=
      continuousOn_iff_continuous_domRestrict.mpr (continuous_centeredRecord_bounded M n ω (ht.trans hu.le) hf hb)
    exact (hc t ⟨ht,hu.le⟩).mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE hu)
      (Icc_subset_Icc_left ht))
  | inr j =>
    simp only [recordCutTest,centeredRecord,fluidRecordMean_cutTest]
    exact continuousWithinAt_const.mul ((continuousWithinAt_movingCut_recordAt M n ω (F.base j) t).sub
      (continuous_fluidLiveMean_borel M (F.continuous_base j).measurable (F.bounded_base j).choose_spec).continuousWithinAt)

theorem recordCut_raw_modulus_lpNorm (M : Model d) (F : Tests M m l) {H : ℝ} (hH : 0 ≤ H)
    (i : Fin m ⊕ Fin l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      let X := fun ω => timeModulus (fun t : ClockInterval H => fluctuation M F n ω t (recordCutCoord i)) δ
      MemLp X 2 (runLaw M.toSamplerData n) ∧ lpNorm X 2 (runLaw M.toSamplerData n) ≤ ε := by
  simp_rw [fluctuation_recordCut_eq_centeredRecord]
  cases i with
  | inl j =>
    have h := record_props M F j
    filter_upwards [fixedRecord_timeModulus_lpNorm M hH h.1 h.2 hε] with δ hδ
    exact Eventually.of_forall (hδ ·)
  | inr j =>
    exact movingCut_timeModulus_lpNorm M hH (F.continuous_base j).measurable (F.bounded_base j).choose_spec hε

def recordCutPolygonPath (M : Model d) (F : Tests M m l) (n : ℕ) (H : ℝ) (i : Fin m ⊕ Fin l)
    (ω : Noise M.toSamplerData n) : C(ClockInterval H, ℝ) :=
  ⟨fun t => polygon H (n+2) (fluctuation M F n ω) t (recordCutCoord i),
    (continuous_apply (recordCutCoord i)).comp (polygonPath (by omega : 0 < n+2) H (fluctuation M F n ω)).continuous⟩

theorem measurable_recordCutPolygonPath (M : Model d) (F : Tests M m l) (n : ℕ) (H : ℝ) (i : Fin m ⊕ Fin l) :
    Measurable (recordCutPolygonPath M F n H i) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun ω => polygon H (n+2) (fluctuation M F n ω) t (recordCutCoord i))
  unfold polygon
  split_ifs
  · exact measurable_recordCutValue M F n _ i
  · exact ((measurable_recordCutValue M F n _ i).const_mul _).add ((measurable_recordCutValue M F n _ i).const_mul _)

theorem isTightMeasureSet_recordCutPolygonPath (M : Model d) (F : Tests M m l) {H : ℝ} (hH : 0 ≤ H)
    (i : Fin m ⊕ Fin l) :
    IsTightMeasureSet (range fun n => (runLaw M.toSamplerData n).map (recordCutPolygonPath M F n H i)) := by
  apply isTightMeasureSet_of_asymptotic_timeModulus_lpNorm hH _ _ (fun n => measurable_recordCutPolygonPath M F n H i)
  · let z : ClockInterval H := ⟨0,le_rfl,hH⟩
    let f := recordCutTest M F 0 i
    have h := physicalWordSpan_measurable_bound M (fun j => (F.continuous_base j).measurable)
      F.bounded_base (recordCutTest_mem_physicalWordSpan M F (t := 0) le_rfl i)
    have he (n) (ω : Noise M.toSamplerData n) : recordCutPolygonPath M F n H i ω z =
        fixedRecordPath M n hH h.1 h.2 ω z := by
      change polygon H (n+2) (fluctuation M F n ω) 0 (recordCutCoord i) = centeredRecord M n ω 0 f
      by_cases h0 : H = 0
      · simp [polygon,h0,fluctuation_recordCut_eq_centeredRecord,f]
      · simp [polygon,h0,Ne.symm h0,fluctuation_recordCut_eq_centeredRecord,f]
    change IsTightMeasureSet (range fun n => (runLaw M.toSamplerData n).map (fun ω => recordCutPolygonPath M F n H i ω z))
    simp_rw [he]
    exact isTightMeasureSet_map_continuous_comp (X := fun n => fixedRecordPath M n hH h.1 h.2)
      (f := fun x : C(ClockInterval H, ℝ) => x z) _ (fun n => measurable_fixedRecordPath M n hH h.1 h.2)
      (isTightMeasureSet_fixedRecordPath M hH h.1 h.2) (continuous_eval_const z)
  · intro ε hε
    exact polygon_timeModulus_lpNorm_of_raw (recordCutCoord i) (fluctuation M F)
      (fun n ω => ⟨_, (recordCut_raw_bound M F n H i).choose_spec ω⟩)
      (fun n δ => (continuous_timeModulus δ).measurable.comp (measurable_recordCutPolygonPath M F n H i))
      (fun _ => recordCut_raw_modulus_lpNorm M F hH i) hε

theorem recordCutPolygon_eval_error_L2 (M : Model d) (F : Tests M m l) {H : ℝ} (hH : 0 ≤ H)
    (t : ClockInterval H) (i : Fin m ⊕ Fin l) :
    let E := fun n ω => recordCutPolygonPath M F n H i ω t - fluctuation M F n ω t (recordCutCoord i)
    (∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n)) ∧
      Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  intro E
  let w := fun n (ω : Noise M.toSamplerData n) (u : ClockInterval H) => fluctuation M F n ω u (recordCutCoord i)
  have hb n := (recordCut_raw_bound M F n H i).choose_spec
  have he (n) (ω) : |E n ω| ≤ timeModulus (w n ω) (2 / population n) := by
    change |polygon H (n+2) (fluctuation M F n ω) t (recordCutCoord i) -
      fluctuation M F n ω t (recordCutCoord i)| ≤ _
    simpa only [w,Real.dist_eq, Nat.cast_add, Nat.cast_ofNat, population]
      using polygon_error_le_timeModulus (by omega : 0 < n+2) (fluctuation M F n ω) (recordCutCoord i) ⟨_,hb n ω⟩ t
  refine ⟨fun n => ?_, lpNorm_tendsto_zero_of_mesh_modulus w (fun n ω => ⟨_,hb n ω⟩)
    (fun _ => recordCut_raw_modulus_lpNorm M F hH i) he⟩
  have hm := ((ContinuousMap.measurable_eval t).comp (measurable_recordCutPolygonPath M F n H i)).sub
    (measurable_recordCutValue M F n t i)
  apply MemLp.of_bound hm.aestronglyMeasurable (2 * (recordCut_raw_bound M F n H i).choose)
  apply ae_of_all
  intro ω
  have hpos := (abs_nonneg _).trans (hb n ω t)
  refine (he n ω).trans (timeModulus_le (by positivity) (fun s u _ => ?_))
  rw [Real.dist_eq]
  linarith [abs_sub (w n ω s) (w n ω u),hb n ω s,hb n ω u]

end NestedSampling
