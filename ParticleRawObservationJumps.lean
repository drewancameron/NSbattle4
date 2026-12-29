module

public import ParticleAdaptiveObservations
public import ParticleRawLiveMoments
public import ParticleAdaptiveCutRaw
public import ObservationSupMoments
import InitialObservationCLT
import EvidenceCentre

/-! # Common jump expansion of the full adaptive observation vector

All record coordinates use the same finite set of shell clocks. The grid
contribution includes both physical cutoffs, their logs, the post-replacement
live means and all three completed evidence coordinates. One expansion
therefore represents even simultaneous jumps of the two kinds.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d m l : ℕ} {M : Model d} {H : ℝ} {ι : Type*} [Fintype ι]
variable (A : AdaptiveRule M) (F : Tests M m l)

/-- General finite indexing, with one shell clock per historical label. -/
theorem finiteJumpExpansion_indexed_recordCut (G : ι → RecordCutTest d)
    (hH : 0 ≤ H) (n : ℕ) :
    finiteJumpExpansion (fun (ω : Noise M.toSamplerData n) (t : ClockInterval H) i =>
      A.centeredRecord n ω t ((G i).test M t)) := by
  let e := Fintype.equivFin ι
  let L := G ∘ e.symm
  refine ⟨HorizonRecord n H, inferInstance, _, _, _,
    measurable_optionalPathVector (some ∘ e) _ (A.measurable_recordCutFixedTerm L hH n),
    fun k => measurable_optionalPathVector (some ∘ e) _ (A.measurable_recordCutJumpTerm L n k),
    fun k => (measurable_recordShellClock M hH).comp (A.measurable_horizonPosition n k), ?_⟩
  intro ω t
  funext i
  simp only [Pi.add_apply,Finset.sum_apply,ite_apply,Pi.zero_apply]
  have he : L (e i) = G i := congrArg G (e.symm_apply_apply i)
  rw [← he]
  exact A.recordCutValue_eq_clockSum L hH n ω (e i) t

private def historyMark : Coord m l ⊕ EvidencePart → RecordCutTest d
  | .inl (.record i) =>
    ⟨F.record i,(F.record_measurable_bounded i).1,(F.record_measurable_bounded i).2,false⟩
  | .inl (.cut i) => ⟨F.base i,(F.continuous_base i).measurable,F.bounded_base i,true⟩
  | _ => ⟨fun _ => 0,measurable_const,⟨0,fun _ => abs_zero.le⟩,false⟩

private def completedValue (n k : ℕ) (ω : Noise M.toSamplerData n) :
    Coord m l ⊕ EvidencePart → ℝ
  | .inl .current => A.currentMass n ω k
  | .inl .revealed => A.revealedMass n ω k
  | .inl .currentClock => -Real.log (A.currentMass n ω k)
  | .inl .revealedClock => -Real.log (A.revealedMass n ω k)
  | .inl (.live i) => A.liveMean n ω k (F.base i)
  | .inl .evidence | .inr .total => A.totalAtIndex n ω k
  | .inr .dead => A.dead n ω k
  | .inr .remainder => A.remainder n ω k
  | _ => 0

private def completedCentre (t : ℝ) : Coord m l ⊕ EvidencePart → ℝ
  | .inl (.record _) | .inl (.cut _) => 0
  | .inl c => centre M F t c
  | .inr .total => M.evidence
  | .inr .dead => deadCentre M t
  | .inr .remainder => remainderCentre M t

private theorem measurable_completedValue (n k : ℕ) (c : Coord m l ⊕ EvidencePart) :
    Measurable (fun ω => A.completedValue F n k ω c) := by
  have hd : Measurable (fun ω => A.dead n ω k) :=
    Finset.measurable_fun_sum _ fun i _ =>
      (M.toSamplerData.likelihood_measurable.comp (A.measurable_deleted n (i+1))).const_mul _
  have hr : Measurable (fun ω => A.remainder n ω k) :=
    (A.measurable_liveMean n k M.toSamplerData.likelihood_measurable).const_mul _
  rcases c with c | (_ | _ | _)
  · cases c with
    | record | cut => exact measurable_const
    | current => exact A.measurable_currentMass n k
    | revealed => exact A.measurable_revealedMass n k
    | currentClock => exact (A.measurable_currentMass n k).log.neg
    | revealedClock => exact (A.measurable_revealedMass n k).log.neg
    | live i => exact A.measurable_liveMean n k (F.continuous_base i).measurable
    | evidence => exact hd.add hr
  · exact hd
  · exact hr
  · exact hd.add hr

private theorem continuous_completedCentre (c : Coord m l ⊕ EvidencePart) :
    Continuous (fun t => completedCentre F t c) := by
  rcases c with c | (_ | _ | _)
  · cases c with
    | record | cut | evidence => exact continuous_const
    | current | revealed => exact Real.continuous_exp.comp continuous_id.neg
    | currentClock | revealedClock => exact continuous_id
    | live i =>
      exact continuous_fluidLiveMean_borel M (F.continuous_base i).measurable
        (F.bounded_base i).choose_spec
  · have he : deadCentre M = fun t => M.evidence - remainderCentre M t :=
      funext fun t => eq_sub_of_add_eq (deadCentre_add_remainderCentre M t)
    exact show Continuous (deadCentre M) by rw [he]; exact continuous_const.sub (continuous_remainderCentre M)
  · exact continuous_remainderCentre M
  · exact continuous_const

/-- The entire observation, with arbitrary finite selections and repetitions. -/
theorem finiteJumpExpansion_indexed_extended (hH : 0 ≤ H)
    (i : ι → Coord m l ⊕ EvidencePart) (n : ℕ) :
    finiteJumpExpansion (fun (ω : Noise M.toSamplerData n) (t : ClockInterval H) j =>
      A.extended F n ω t (i j)) := by
  let z := fun k ω j => Real.sqrt (population n) * A.completedValue F n k ω (i j)
  have hz (k) : Measurable (z k) :=
    Measurable.of_eval fun j => (A.measurable_completedValue F n k (i j)).const_mul _
  let p : C(ClockInterval H, ι → ℝ) :=
    ⟨fun t j => Real.sqrt (population n) * completedCentre F t (i j),
      continuous_pi fun j => continuous_const.mul
        ((continuous_completedCentre F (i j)).comp continuous_subtype_val)⟩
  convert (A.finiteJumpExpansion_indexed_recordCut (historyMark F ∘ i) hH n).add
    (finiteJumpExpansion_completed n hH z hz p) using 1
  funext ω t j
  change A.extended F n ω t (i j) =
    A.centeredRecord n ω t ((historyMark F (i j)).test M t) +
      (Real.sqrt (population n) * A.completedValue F n (completed n t) ω (i j) -
       Real.sqrt (population n) * completedCentre F t (i j))
  have hzero : A.centeredRecord n ω t (fun _ => 0) = 0 := by
    simp [centeredRecord,recordAt,recordMean,liveMean,fluidRecordMean]
  rcases i j with (_ | _ | _ | _ | _ | _ | _ | _) | (_ | _ | _) <;>
    simp [extended,scaled,observe,historyMark,RecordCutTest.test,completedValue,
      completedCentre,centre,hzero,mul_sub] <;>
    simp [centeredRecord,fluidRecordMean_cutTest,mul_sub]

theorem finiteJumpExpansion_scaled (hH : 0 ≤ H) (n : ℕ) :
    finiteJumpExpansion (fun (ω : Noise M.toSamplerData n) (t : ClockInterval H) =>
      A.scaled F n ω t) :=
  A.finiteJumpExpansion_indexed_extended F hH Sum.inl n

theorem finiteJumpExpansion_extended (hH : 0 ≤ H) (n : ℕ) :
    finiteJumpExpansion (fun (ω : Noise M.toSamplerData n) (t : ClockInterval H) =>
      A.extended F n ω t) :=
  A.finiteJumpExpansion_indexed_extended F hH id n

/-- Actual raw path on every stream, including at the last knot. -/
def scaledRawPath (hH : 0 ≤ H) (n : ℕ) : Noise M.toSamplerData n → DPath H (Coord m l) :=
  (A.finiteJumpExpansion_scaled F hH n).path

@[simp] theorem scaledRawPath_apply (hH : 0 ≤ H) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
    (A.scaledRawPath F hH n ω).val t = A.scaled F n ω t := rfl

theorem measurable_scaledRawPath (hH : 0 ≤ H) (n : ℕ) :
    Measurable (A.scaledRawPath F hH n) :=
  (A.finiteJumpExpansion_scaled F hH n).measurable_path hH

/-- The raw càdlàg vector with dead, remainder and total observations appended. -/
def extendedRawPath (hH : 0 ≤ H) (n : ℕ) :
    Noise M.toSamplerData n → DPath H (Coord m l ⊕ EvidencePart) :=
  (A.finiteJumpExpansion_extended F hH n).path

@[simp] theorem extendedRawPath_apply (hH : 0 ≤ H) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
    (A.extendedRawPath F hH n ω).val t = A.extended F n ω t := rfl

theorem measurable_extendedRawPath (hH : 0 ≤ H) (n : ℕ) :
    Measurable (A.extendedRawPath F hH n) :=
  (A.finiteJumpExpansion_extended F hH n).measurable_path hH

/-- The polygon uses the actual observation at H, including a final partial cell. -/
def scaledPolygonPath (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    LimitPaths H (Coord m l) :=
  polygonPath (by omega : 0 < n+2) H (A.scaled F n ω)

@[simp] theorem scaledPolygonPath_apply (H : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
    A.scaledPolygonPath F H n ω t = polygon H (n+2) (A.scaled F n ω) t := rfl

theorem measurable_scaledPolygonPath (hH : 0 ≤ H) (n : ℕ) :
    Measurable (A.scaledPolygonPath F H n) :=
  measurable_polygonPath (by omega : 0 < n+2) (A.scaled F n)
    (fun t ht i => (measurable_pi_apply i).comp
      ((A.finiteJumpExpansion_scaled F hH n).measurable_value ⟨t,ht⟩))

end ParticleReview.AdaptiveRule
