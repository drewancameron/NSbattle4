module

public import LiveProjectionMap
public import RecordCutPolygonCLT

/-! # Joint projection of the record, strict cuts and live fluctuations in G5.42 -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ} {H : ℝ} {ι : Type*}

/-- Record and strict-cut slots followed by all challenge live leaves. -/
def recordCutLiveCoord (i : ι → Fin m ⊕ Fin l) : ι ⊕ Fin l → Coord m l :=
  Sum.elim (recordCutCoord ∘ i) Coord.live

def recordCutLiveProjectionPath (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (idx : Fin l → ι) (w : LimitPaths H ι) : LimitPaths H (ι ⊕ Fin l) where
  toFun t := Sum.elim (w t) (liveProjectionPath M F hH idx w t)
  continuous_toFun := by
    apply continuous_pi
    rintro (k|k)
    · exact (continuous_apply k).comp w.continuous
    · exact (continuous_apply k).comp (liveProjectionPath M F hH idx w).continuous

theorem continuous_recordCutLiveProjectionPath [Fintype ι] (M : Model d) (F : Tests M m l)
    (hH : 0 ≤ H) (idx : Fin l → ι) : Continuous (recordCutLiveProjectionPath M F hH idx) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro j
  cases j with
  | inl k =>
    change Continuous (fun p : LimitPaths H ι × ClockInterval H => p.1 p.2 k)
    fun_prop
  | inr k =>
    change Continuous (fun p : LimitPaths H ι × ClockInterval H => liveProjectionPath M F hH idx p.1 p.2 k)
    have hg := continuous_liveProjectionPath M F hH idx
    fun_prop

end NestedSampling
