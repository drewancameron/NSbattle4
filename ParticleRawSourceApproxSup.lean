module

public import ParticleRawSourceApprox
public import ParticleRawObservationJumps

/-! # The actual uniform distance between the joint source and its approximation -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set
namespace ParticleReview
variable {H : ℝ}

/-- Finite-jump paths and continuous approximants on the same row.
The closed-interval supremum includes the final value even when it is a jump. -/
theorem measurable_uniform_distance {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (hH : 0 ≤ H)
    {X : Ω → ClockInterval H → ι → ℝ} (hx : finiteJumpExpansion X)
    {Y : Ω → LimitPaths H ι} (hy : Measurable Y) :
    Measurable (fun ω => ⨆ t : ClockInterval H, ‖X ω t - Y ω t‖) := by
  let e := fun ω s => ‖X ω (projIcc 0 H hH s) - Y ω (projIcc 0 H hH s)‖
  have he : (fun ω => ⨆ t : ClockInterval H, ‖X ω t - Y ω t‖) = supError H e := by
    funext ω
    apply iSup_congr
    intro t
    simp only [e,projIcc_of_mem _ t.2,abs_norm]
  rw [he]
  apply measurable_supError_of_right hH
  · exact fun _ _ => ((hx.measurable_value _).sub (ContinuousMap.measurable_iff_eval.mp hy _)).norm
  · intro ω t _
    exact (((hx.cadlag ω _).1.sub (Y ω).continuous.continuousWithinAt).norm).comp
      continuous_projIcc.continuousWithinAt (fun _ ht => monotone_projIcc hH ht)
  · intro ω
    obtain ⟨B,hB⟩ := hx.bounded ω
    refine ⟨B + ‖Y ω‖,fun s _ => (abs_norm _).le.trans ((norm_sub_le _ _).trans ?_)⟩
    exact add_le_add (hB (mem_range_self _)) ((Y ω).norm_coe_le_norm _)

variable {d m l : ℕ} (M : Model d) (F : Tests M m l) (A : AdaptiveRule M) {κ : ℝ}

/-- Uniform source distance from G5.31–32 and G5.41 on each original row.
The maximum over coordinates and the time supremum precede the row norm. -/
theorem rawSourcePolygon_distance (hκ : 0 < κ) (hH : 0 ≤ H)
    (hA : A = rawRule M κ ∨ A = rawOracleRule M κ) :
    let D := fun n ω => ⨆ t : ClockInterval H,
      ‖(fun u => A.scaled (evidenceTests M F) n ω t (fullSourceCoord m l u)) -
          rawSourcePolygon M F A hH n ω t‖
    (∀ n, Measurable (D n)) ∧ RowL2 M D := by
  intro D
  have hm (n) : Measurable (D n) :=
    measurable_uniform_distance hH (A.finiteJumpExpansion_indexed_extended (evidenceTests M F)
      hH (fun u => .inl (fullSourceCoord m l u)) n) (measurable_rawSourcePolygon M F A hH n)
  obtain ⟨E,_,he,hb⟩ := rawSourcePolygon_raw_error M F A hκ hH hA
  refine ⟨hm,he.of_dom (fun n => (hm n).aestronglyMeasurable) ?_⟩
  intro n ω
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  rw [abs_of_nonneg (show 0 ≤ D n ω from Real.iSup_nonneg fun _ => norm_nonneg _)]
  exact ciSup_le (hb n ω)

end ParticleReview
