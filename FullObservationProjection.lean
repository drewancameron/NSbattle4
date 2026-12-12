module

public import EvidenceProjectionMap
public import LiveJointProjection
public import Mathlib.Analysis.Normed.Operator.Mul

/-! # The auxiliary likelihood record and the full G5.14 path projection -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ} {H : ℝ}

/-- Adjoin likelihood as a fixed historical record while retaining the physical leaf family. -/
def evidenceTests (M : Model d) (F : Tests M m l) : Tests M (m+1) l where
  base := F.base
  continuous_base := F.continuous_base
  bounded_base := F.bounded_base
  oneIndex := F.oneIndex
  likelihoodIndex := F.likelihoodIndex
  one_eq := F.one_eq
  likelihood_eq := F.likelihood_eq
  record := Fin.cases M.likelihood F.record
  record_span := Fin.cases (Submodule.subset_span ⟨F.likelihoodIndex,[],F.likelihood_eq.symm⟩) F.record_span

abbrev FullSourceSlot (m l : ℕ) := Fin ((m+1)+l) ⊕ Fin l
def fullSourceList (m l : ℕ) : Fin ((m+1)+l) → Fin (m+1) ⊕ Fin l := finSumFinEquiv.symm
def fullSourceCoord (m l : ℕ) : FullSourceSlot m l → Coord (m+1) l :=
  recordCutLiveCoord (fullSourceList m l)

def fullSourceRecord (j : Fin m) : FullSourceSlot m l := .inl (Fin.castAdd l j.succ)
def fullSourceLikelihood (m l : ℕ) : FullSourceSlot m l := .inl (Fin.castAdd l 0)
def fullSourceCut (j : Fin l) : FullSourceSlot m l := .inl (Fin.natAdd (m+1) j)
def fullSourceLive (j : Fin l) : FullSourceSlot m l := .inr j

@[simp] theorem fullSourceCoord_record (j : Fin m) :
    fullSourceCoord m l (fullSourceRecord j) = .record j.succ := by
  simp [fullSourceCoord,fullSourceRecord,recordCutLiveCoord,fullSourceList,recordCutCoord]
@[simp] theorem fullSourceCoord_likelihood :
    fullSourceCoord m l (fullSourceLikelihood m l) = .record 0 := by
  simp [fullSourceCoord,fullSourceLikelihood,recordCutLiveCoord,fullSourceList,recordCutCoord]
@[simp] theorem fullSourceCoord_cut (j : Fin l) :
    fullSourceCoord m l (fullSourceCut j) = .cut j := by
  simp [fullSourceCoord,fullSourceCut,recordCutLiveCoord,fullSourceList,recordCutCoord]
@[simp] theorem fullSourceCoord_live (j : Fin l) :
    fullSourceCoord m l (fullSourceLive j) = .live j := rfl

/-- Read a single continuous scalar path from the common vector clock. -/
def sourceSlotPath (u : FullSourceSlot m l) :
    LimitPaths H (FullSourceSlot m l) →L[ℝ] C(ClockInterval H,ℝ) where
  toFun w := ⟨fun t => w t u,(continuous_apply _).comp w.continuous⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ContinuousMap.continuous_of_continuous_uncurry _ ((continuous_apply u).comp continuous_eval)

def fullObservationComponent (M : Model d) (F : Tests M m l) (hH : 0 ≤ H) :
    Coord m l → LimitPaths H (FullSourceSlot m l) →L[ℝ] C(ClockInterval H,ℝ)
  | .record i => sourceSlotPath (fullSourceRecord i)
  | .cut i => sourceSlotPath (fullSourceCut i)
  | .live i => sourceSlotPath (fullSourceLive i)
  | .current | .revealed =>
    let weight : C(ClockInterval H,ℝ) := ⟨fun t => -r t,(continuous_exp.comp continuous_subtype_val.neg).neg⟩
    (ContinuousLinearMap.mul ℝ _ weight).comp (sourceSlotPath (fullSourceCut F.oneIndex))
  | .currentClock | .revealedClock => sourceSlotPath (fullSourceCut F.oneIndex)
  | .evidence => (evidenceProjectionPath hH).comp
      ((sourceSlotPath (fullSourceLikelihood m l)).prod (sourceSlotPath (fullSourceLive F.likelihoodIndex)))

/-- Project the augmented record, cut and live vector to every observation on
the physical clock. Both masses and both clocks use the same strict cut. -/
def fullObservationProjection (M : Model d) (F : Tests M m l) (hH : 0 ≤ H) :
    LimitPaths H (FullSourceSlot m l) →L[ℝ] LimitPaths H (Coord m l) where
  toFun w := ContinuousMap.pi (fun c => fullObservationComponent M F hH c w)
  map_add' w v := by
    ext t c
    exact congrArg (fun y : C(ClockInterval H,ℝ) => y t) ((fullObservationComponent M F hH c).map_add w v)
  map_smul' a w := by
    ext t c
    exact congrArg (fun y : C(ClockInterval H,ℝ) => y t) ((fullObservationComponent M F hH c).map_smul a w)
  cont := continuous_pi_fixedPaths.comp (continuous_pi (fun c => (fullObservationComponent M F hH c).continuous))

/-- This path operator implements the two projections in the definition of
the challenge covariance, including the open-interval evidence integral. -/
theorem fullObservationProjection_projectField (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (w : LimitPaths H (FullSourceSlot m l)) (X : ℝ → (Point d → ℝ) → ℝ)
    (h : ∀ (s : ClockInterval H) u, w s u = projectField M (evidenceTests M F) X s (fullSourceCoord m l u))
    (s : ClockInterval H) (c : Coord m l) :
    fullObservationProjection M F hH w s c = projectField M F X s c := by
  have hrec (t : ClockInterval H) j : w t (fullSourceRecord j) = X t (F.record j) := by
    simpa [projectField,evidenceTests] using h t (fullSourceRecord j)
  have hL (t : ClockInterval H) : w t (fullSourceLikelihood m l) = X t M.likelihood := by
    simpa [projectField,evidenceTests] using h t (fullSourceLikelihood m l)
  have hcut (t : ClockInterval H) j : w t (fullSourceCut j) = X t (cutTest M (r t) (F.base j)) := by
    simpa [projectField,evidenceTests] using h t (fullSourceCut j)
  have hlive (t : ClockInterval H) j : w t (fullSourceLive j) = liveProjection M X t (F.base j) := by
    simpa [projectField,evidenceTests] using h t (fullSourceLive j)
  cases c with
  | record j => exact hrec s j
  | cut j => exact hcut s j
  | live j => exact hlive s j
  | current | revealed =>
    change -(r s) * w s (fullSourceCut F.oneIndex) = _
    rw [hcut,F.one_eq]; rfl
  | currentClock | revealedClock =>
    change w s (fullSourceCut F.oneIndex) = _
    rw [hcut,F.one_eq]; rfl
  | evidence =>
    exact evidenceProjectionPath_eq_Ioo hH _ (fun s => X s M.likelihood)
      (fun s => liveProjection M X s M.likelihood) (fun s => (hL s).symm)
      (fun s => by
        change liveProjection M X s M.likelihood = w s (fullSourceLive F.likelihoodIndex)
        simpa only [F.likelihood_eq] using (hlive s F.likelihoodIndex).symm) s

end NestedSampling
