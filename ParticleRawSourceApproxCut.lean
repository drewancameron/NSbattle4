module

public import ParticleRawSource
import all ParticleFloorTransfer

/-! # Uniform interpolation error for records and cuts on the raw samplers

Transfer the vanishing interpolation error from G5.31 on each bounded
reference. Interpolation contracts the uniform distance on the original row.
The endpoint of a partial final cell is the actual observation at H.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set
namespace ParticleReview
variable {d a : ℕ} {M : Model d} {κ H : ℝ} {A : AdaptiveRule M}

/-- Affine interpolation is a contraction for the uniform norm even when
the two input paths have jumps at different times. -/
private theorem polygon_distance_le {N : ℕ} (hN : 0 < N) {w v : ℝ → Fin a → ℝ}
    {C : ℝ} (hb : ∀ t : ClockInterval H, ‖w t - v t‖ ≤ C) (t : ClockInterval H) :
    ‖polygon H N w t - polygon H N v t‖ ≤ C := by
  have he : polygon H N w t - polygon H N v t = polygon H N (w-v) t := by
    unfold polygon
    split
    · rfl
    · ext i
      simp only [Pi.sub_apply]
      ring
  rw [he]
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hb t))).mpr
  intro i
  rw [← dist_zero_right]
  apply dist_polygon_le_of_nearby hN
  intro u _
  rw [dist_zero_right]
  exact (norm_le_pi_norm (w u - v u) i).trans (hb u)

/-- The interpolation consequence of G5.31 with any fixed record and moving-cut list on either raw rule. -/
theorem raw_recordCut_polygon_error (hκ : 0 < κ) (hH : 0 ≤ H)
    (hA : A = rawRule M κ ∨ A = rawOracleRule M κ) (G : Fin a → RecordCutTest d) :
    let E := fun n ω => pathSup H (A.recordCutValue G n ω - A.recordCutPolygon G H n ω)
    (∀ n, Measurable (E n)) ∧ RowL2 M E := by
  intro E
  have hm (n) : Measurable (E n) :=
    measurable_polygon_pathSup_error hH (by omega : 0 < n+2) (A.recordCutValue G n)
      (fun t _ => A.measurable_recordCutValue G n t)
      (fun ω t ht i => A.continuousWithinAt_recordCutValue G n ω i t ht.1)
      (fun ω i => ⟨_,(A.recordCut_raw_bound G n H i).choose_spec ω⟩)
  obtain ⟨c,C,band⟩ := rawBand_exists M hκ H
  obtain ⟨S,hS,agree⟩ := band.reference hH hA
  let F := fun i => PhysicalTest.recordCut (G i)
  obtain ⟨R,_,hr,hd⟩ := AdaptiveRule.agreement_gap (A := A) (S := S) F hH
    (measurableSet_clipActivation M c C κ H) (band.activation_tendsto hH)
    (fun n ω hh => (agree n ω hh).physicalValue F)
    (raw_moments_both M hκ hH hA) band.pos band.lt.le hS
  let D := fun n ω => pathSup H (S.recordCutValue G n ω - S.recordCutPolygon G H n ω)
  have hd' : RowL2 M D := (S.recordCut_polygon_pathSup_error κ band.pos band.lt.le hS G hH).2
  refine ⟨hm,((hr.add hd').add hr).of_dom (fun n => (hm n).aestronglyMeasurable) ?_⟩
  intro n ω
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  have hr' (t : ClockInterval H) :
      ‖A.recordCutValue G n ω t - S.recordCutValue G n ω t‖ ≤ R n ω := hd n ω t
  rw [abs_of_nonneg (show 0 ≤ E n ω from Real.iSup_nonneg fun _ => norm_nonneg _)]
  apply ciSup_le
  intro t
  have hp := polygon_distance_le (by omega : 0 < n+2) (w := A.recordCutValue G n ω)
    (v := S.recordCutValue G n ω) hr' t
  rw [norm_sub_rev] at hp
  exact (norm_sub_le_norm_sub_add_norm_sub _ (S.recordCutPolygonPath G H n ω t) _).trans
    (add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ (S.recordCutValue G n ω t) _).trans
      (add_le_add (hr' t) (S.recordCut_error_le G hH n ω t))) hp)

end ParticleReview
