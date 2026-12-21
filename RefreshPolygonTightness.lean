module

public import RefreshMovingModulus
public import RefreshRecordCLT
public import RecordCutPolygonError
public import AsymptoticPathTightness
public import FixedRecordPathCLT

/-! # Tightness and terminal comparison for scheduled record and strict-cut polygons (G5.31–32) -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace NestedSampling.RefreshSchedule
variable {d m l : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem measurable_recordCutValue (F : RefreshTests M S.moves m l) (n : ℕ) (t : ℝ) (i : Fin m ⊕ Fin l) :
    Measurable (fun ω => S.fluctuation F n ω t (recordCutCoord i)) := by
  simp_rw [fluctuation_recordCut_eq_centeredRecord]
  apply S.measurable_centeredRecord_param n measurable_id measurable_const
  apply Measurable.comp _ measurable_snd
  exact (S.recordCutTest_measurable_bound F t i).1

theorem recordCut_raw_bound (F : RefreshTests M S.moves m l) (n : ℕ) (H : ℝ) (i : Fin m ⊕ Fin l) :
    ∃ B : ℝ, ∀ ω (t : ClockInterval H), |S.fluctuation F n ω t (recordCutCoord i)| ≤ B := by
  simp_rw [fluctuation_recordCut_eq_centeredRecord]
  cases i with
  | inl j =>
    obtain ⟨hf,B,hb⟩ := F.record_measurable_bound S.markov_moves j
    refine ⟨2 * Real.sqrt (population n) * (1+H) * B, fun ω t => ?_⟩
    apply (S.abs_centeredRecord_le n ω t.2.1 hf hb).trans
    have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
    gcongr
    exact t.2.2
  | inr j =>
    exact ⟨_,fun ω t => S.movingCutRecord_bound n (F.continuous_base j).measurable
      (F.bounded_base j).choose_spec ω t (r t)⟩

theorem continuousWithinAt_recordCutValue (F : RefreshTests M S.moves m l) (n : ℕ)
    (ω : Noise M.toSamplerData n) (i : Fin m ⊕ Fin l) (t : ℝ) (ht : 0 ≤ t) :
    ContinuousWithinAt (fun s => S.fluctuation F n ω s (recordCutCoord i)) (Ici t) t := by
  simp_rw [fluctuation_recordCut_eq_centeredRecord]
  cases i with
  | inl j =>
    obtain ⟨hf,B,hb⟩ := F.record_measurable_bound S.markov_moves j
    have hu : t < t + 1 := by linarith
    have hc : ContinuousOn (fun s => S.centeredRecord n ω s (F.record j)) (Icc 0 (t+1)) :=
      continuousOn_iff_continuous_domRestrict.mpr (S.continuous_centeredRecord_bounded n ω (ht.trans hu.le) hf hb)
    exact (hc t ⟨ht,hu.le⟩).mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE hu)
      (Icc_subset_Icc_left ht))
  | inr j =>
    simp only [recordCutTest,centeredRecord,fluidRecordMean_cutTest]
    exact continuousWithinAt_const.mul ((S.continuousWithinAt_movingCut_recordAt n ω (F.base j) t).sub
      (continuous_fluidLiveMean_borel M (F.continuous_base j).measurable (F.bounded_base j).choose_spec).continuousWithinAt)

theorem recordCut_raw_modulus_lpNorm (hrev : S.Reversible) (F : RefreshTests M S.moves m l) {H : ℝ} (hH : 0 ≤ H)
    (i : Fin m ⊕ Fin l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      let X := fun ω => timeModulus (fun t : ClockInterval H => S.fluctuation F n ω t (recordCutCoord i)) δ
      MemLp X 2 (runLaw M.toSamplerData n) ∧ lpNorm X 2 (runLaw M.toSamplerData n) ≤ ε := by
  simp_rw [fluctuation_recordCut_eq_centeredRecord]
  cases i with
  | inl j =>
    have h := F.record_measurable_bound S.markov_moves j
    filter_upwards [S.fixedRecord_timeModulus_lpNorm hrev hH h.1 h.2 hε] with δ hδ
    exact Eventually.of_forall (hδ ·)
  | inr j =>
    exact S.movingCut_timeModulus_lpNorm hrev hH (F.continuous_base j).measurable (F.bounded_base j).choose_spec hε

def recordCutPolygonPath (F : RefreshTests M S.moves m l) (n : ℕ) (H : ℝ) (i : Fin m ⊕ Fin l)
    (ω : Noise M.toSamplerData n) : C(ClockInterval H, ℝ) :=
  ⟨fun t => polygon H (n+2) (S.fluctuation F n ω) t (recordCutCoord i),
    (continuous_apply (recordCutCoord i)).comp (polygonPath (by omega : 0 < n+2) H (S.fluctuation F n ω)).continuous⟩

theorem measurable_recordCutPolygonPath (F : RefreshTests M S.moves m l) (n : ℕ) (H : ℝ) (i : Fin m ⊕ Fin l) :
    Measurable (S.recordCutPolygonPath F n H i) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun ω => polygon H (n+2) (S.fluctuation F n ω) t (recordCutCoord i))
  unfold polygon
  split_ifs
  · exact S.measurable_recordCutValue F n _ i
  · exact ((S.measurable_recordCutValue F n _ i).const_mul _).add ((S.measurable_recordCutValue F n _ i).const_mul _)

theorem isTightMeasureSet_recordCutPolygonPath (hrev : S.Reversible) (F : RefreshTests M S.moves m l) {H : ℝ} (hH : 0 ≤ H)
    (i : Fin m ⊕ Fin l) :
    IsTightMeasureSet (range fun n => (runLaw M.toSamplerData n).map (S.recordCutPolygonPath F n H i)) := by
  apply isTightMeasureSet_of_asymptotic_timeModulus_lpNorm hH _ _ (fun n => S.measurable_recordCutPolygonPath F n H i)
  · let z : ClockInterval H := ⟨0,le_rfl,hH⟩
    let f := S.recordCutTest F 0 i
    have h := S.recordCutTest_measurable_bound F 0 i
    have he (n) (ω : Noise M.toSamplerData n) : S.recordCutPolygonPath F n H i ω z =
        S.fixedRecordPath n hH h.1 h.2 ω z := by
      change polygon H (n+2) (S.fluctuation F n ω) 0 (recordCutCoord i) = S.centeredRecord n ω 0 f
      by_cases h0 : H = 0
      · simp [polygon,h0,fluctuation_recordCut_eq_centeredRecord,f]
      · simp [polygon,h0,Ne.symm h0,fluctuation_recordCut_eq_centeredRecord,f]
    change IsTightMeasureSet (range fun n => (runLaw M.toSamplerData n).map (fun ω => S.recordCutPolygonPath F n H i ω z))
    simp_rw [he]
    exact isTightMeasureSet_map_continuous_comp (X := fun n => S.fixedRecordPath n hH h.1 h.2)
      (f := fun x : C(ClockInterval H, ℝ) => x z) _ (fun n => S.measurable_fixedRecordPath n hH h.1 h.2)
      (S.isTightMeasureSet_fixedRecordPath hrev hH h.1 h.2) (continuous_eval_const z)
  · intro ε hε
    exact polygon_timeModulus_lpNorm_of_raw (recordCutCoord i) (S.fluctuation F)
      (fun n ω => ⟨_, (S.recordCut_raw_bound F n H i).choose_spec ω⟩)
      (fun n δ => (continuous_timeModulus δ).measurable.comp (S.measurable_recordCutPolygonPath F n H i))
      (fun _ => S.recordCut_raw_modulus_lpNorm hrev F hH i) hε

theorem recordCutPolygon_eval_error_L2 (hrev : S.Reversible) (F : RefreshTests M S.moves m l) {H : ℝ} (hH : 0 ≤ H)
    (t : ClockInterval H) (i : Fin m ⊕ Fin l) :
    let E := fun n ω => S.recordCutPolygonPath F n H i ω t - S.fluctuation F n ω t (recordCutCoord i)
    (∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n)) ∧
      Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  intro E
  let w := fun n (ω : Noise M.toSamplerData n) (u : ClockInterval H) => S.fluctuation F n ω u (recordCutCoord i)
  have hb n := (S.recordCut_raw_bound F n H i).choose_spec
  have he (n) (ω) : |E n ω| ≤ timeModulus (w n ω) (2 / population n) := by
    change |polygon H (n+2) (S.fluctuation F n ω) t (recordCutCoord i) -
      S.fluctuation F n ω t (recordCutCoord i)| ≤ _
    simpa only [w,Real.dist_eq, Nat.cast_add, Nat.cast_ofNat, population]
      using polygon_error_le_timeModulus (by omega : 0 < n+2) (S.fluctuation F n ω) (recordCutCoord i) ⟨_,hb n ω⟩ t
  refine ⟨fun n => ?_, lpNorm_tendsto_zero_of_mesh_modulus w (fun n ω => ⟨_,hb n ω⟩)
    (fun _ => S.recordCut_raw_modulus_lpNorm hrev F hH i) he⟩
  have hm := ((ContinuousMap.measurable_eval t).comp (S.measurable_recordCutPolygonPath F n H i)).sub
    (S.measurable_recordCutValue F n t i)
  apply MemLp.of_bound hm.aestronglyMeasurable (2 * (S.recordCut_raw_bound F n H i).choose)
  apply ae_of_all
  intro ω
  have hpos := (abs_nonneg _).trans (hb n ω t)
  refine (he n ω).trans (timeModulus_le (by positivity) (fun s u _ => ?_))
  rw [Real.dist_eq]
  linarith [abs_sub (w n ω s) (w n ω u),hb n ω s,hb n ω u]

variable {H : ℝ} {ι : Type*} [Fintype ι]

/-- The uniform-distance step of G5.32 follows from G5.31 on the actual row laws.
For each finite record and moving-cut list the supremum includes the initial
record and the assigned terminal value, including a shortened final mesh cell. -/
theorem recordCut_polygon_pathSup_error (hrev : S.Reversible) (F : RefreshTests M S.moves m l)
    (hH : 0 ≤ H) (i : ι → Fin m ⊕ Fin l) :
    let W := fun n ω t j => S.fluctuation F n ω t (recordCutCoord (i j))
    let E := fun n ω => pathSup H (W n ω - polygon H (n+2) (W n ω))
    (∀ n, Measurable (E n)) ∧ (∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n)) ∧
      Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) :=
  polygon_pathSup_error_of_timeModulus hH (runLaw M.toSamplerData)
    (fun n ω t j => S.fluctuation F n ω t (recordCutCoord (i j)))
    (fun n t _ j => S.measurable_recordCutValue F n t (i j))
    (fun n ω t ht j => S.continuousWithinAt_recordCutValue F n ω (i j) t ht.1)
    (fun n j => S.recordCut_raw_bound F n H (i j))
    (fun j _ hε => S.recordCut_raw_modulus_lpNorm hrev F hH (i j) hε)

/-- The same bound written with the projection taken after interpolation
of the full challenge vector. -/
theorem recordCut_pathSup_projected_polygon_error (hrev : S.Reversible) (F : RefreshTests M S.moves m l)
    (hH : 0 ≤ H) (i : ι → Fin m ⊕ Fin l) :
    let E := fun n ω => pathSup H (fun t j => S.fluctuation F n ω t (recordCutCoord (i j)) -
      polygon H (n+2) (S.fluctuation F n ω) t (recordCutCoord (i j)))
    (∀ n, Measurable (E n)) ∧ (∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n)) ∧
      Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  have he n (ω : Noise M.toSamplerData n) :
      polygon H (n+2) (fun t j => S.fluctuation F n ω t (recordCutCoord (i j))) =
        fun t j => polygon H (n+2) (S.fluctuation F n ω) t (recordCutCoord (i j)) := by
    funext t j
    unfold polygon
    split_ifs <;> rfl
  simpa only [he, Pi.sub_def] using S.recordCut_polygon_pathSup_error hrev F hH i

end NestedSampling.RefreshSchedule
