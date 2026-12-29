module

public import ParticleRawSourceApproxPath

/-! # Uniform L² approximation of the full source vector on both raw rows

The norm bound holds simultaneously at every observation time. A single
record and cut polygon supplies the likelihood, all fixed marks and the
two moving cuts in each live comparison. The same bound therefore applies
when a mark is repeated or takes a constant value.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set
namespace ParticleReview
variable {d m l : ℕ} (M : Model d) (F : Tests M m l) (A : AdaptiveRule M) {H κ : ℝ}

/-- The exact distance of the physical input to its own interpolation
is measurable, vanishes in L² and bounds every individual coordinate. -/
theorem rawSourceTests_polygon_error (hκ : 0 < κ) (hH : 0 ≤ H)
    (hA : A = rawRule M κ ∨ A = rawOracleRule M κ) :
    let G := rawSourceTests M F
    let D := fun n ω => pathSup H (A.physicalValue G n ω - A.physicalPolygon G H n ω)
    (∀ n, Measurable (D n)) ∧ RowL2 M D ∧ ∀ n ω (t : ClockInterval H) i,
      |A.physicalValue G n ω t i - A.physicalPolygonPath G H n ω t i| ≤ D n ω := by
  simp only [AdaptiveRule.physicalPolygon,AdaptiveRule.physicalPolygonPath,rawSourceTests_physical]
  let L := fun j => (rawSourceTests M F j).basis
  obtain ⟨hm,hd⟩ := raw_recordCut_polygon_error hκ hH hA L
  refine ⟨hm,hd,fun n ω t i => ?_⟩
  exact (norm_le_pi_norm (A.recordCutValue L n ω t - A.recordCutPolygonPath L H n ω t) i).trans
    (A.recordCut_error_le L hH n ω t)

private theorem rawSourcePolygon_live_error (hH : 0 ≤ H) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ClockInterval H) (i : Fin l) {B D U : ℝ}
    (hb : ∀ x, |F.base i x| ≤ B)
    (hd : ∀ j, |A.physicalValue (rawSourceTests M F) n ω t j -
      A.physicalPolygonPath (rawSourceTests M F) H n ω t j| ≤ D)
    (hu : |A.liveResidual n (F.base i) ω t| ≤ U) :
    |A.scaled (evidenceTests M F) n ω t (.live i) - rawSourcePolygon M F A hH n ω t (.inr i)| ≤
      D + (U + B * D) := by
  let w := A.physicalPolygonPath (rawSourceTests M F) H n ω
  let x := A.centeredRecord n ω t (cutTest M (r t) (F.base i))
  let c := liveTraceCoeff M (F.base i) t
  let j := Fin.natAdd (m+1) i
  let u := Fin.natAdd (m+1) F.oneIndex
  have hz : |x - w t j| ≤ D := by
    rw [show x = A.physicalValue (rawSourceTests M F) n ω t j from
      (rawSourceTests_cut M F A n ω t i).symm]
    exact hd j
  have h1 : |A.unitCutValue n ω t - w t u| ≤ D := by
    rw [← rawSourceTests_one M F]
    exact hd u
  have hm : |c * (A.unitCutValue n ω t - w t u)| ≤ B * D := by
    rw [abs_mul]
    exact mul_le_mul (abs_liveTraceCoeff_le M hb t) h1 (abs_nonneg _) ((abs_nonneg _).trans (hb 0))
  rw [rawSourcePolygon_live]
  have hs : |(x - c * A.unitCutValue n ω t) - (w t j - c * w t u)| ≤ D + B * D := by
    rw [sub_sub_sub_comm, ← mul_sub]
    exact (abs_sub ..).trans (add_le_add hz hm)
  exact (abs_sub_le _ (x - c * A.unitCutValue n ω t) _).trans
    ((add_le_add hu hs).trans_eq (by ring))

/-- G5.31 and G5.42 on one physical sample. The same measurable envelope
controls all records, moving cuts and live means before taking the row norm. -/
theorem rawSourcePolygon_raw_error (hκ : 0 < κ) (hH : 0 ≤ H)
    (hA : A = rawRule M κ ∨ A = rawOracleRule M κ) :
    ∃ E : (n : ℕ) → Noise M.toSamplerData n → ℝ,
      (∀ n, Measurable (E n)) ∧ RowL2 M E ∧
      ∀ n ω (t : ClockInterval H),
        ‖(fun u => A.scaled (evidenceTests M F) n ω t (fullSourceCoord m l u)) -
          rawSourcePolygon M F A hH n ω t‖ ≤ E n ω := by
  let G := rawSourceTests M F
  let D := fun n ω => pathSup H (A.physicalValue G n ω - A.physicalPolygon G H n ω)
  let B := fun i => (F.bounded_base i).choose
  let U := fun i n => supError H (A.liveResidual n (F.base i))
  let V := fun i n ω => U i n ω + B i * D n ω
  obtain ⟨hm,hd,hb⟩ := rawSourceTests_polygon_error M F A hκ hH hA
  have hU i := raw_liveComparison hκ hH hA (F.continuous_base i) (F.bounded_base i).choose_spec
  have hV i : RowL2 M (V i) := (hU i).2.add (hd.const_mul (B i))
  have hVm (i n) : Measurable (V i n) :=
    (A.liveResidual_sup n hH (F.continuous_base i) (F.bounded_base i).choose_spec).1.add
      ((hm n).const_mul (B i))
  refine ⟨_,fun n => (hm n).add (Finset.measurable_fun_sum _ fun i _ => hVm i n),
    hd.add (RowL2.sum Finset.univ hV),?_⟩
  intro n ω t
  have hd0 : 0 ≤ D n ω := Real.iSup_nonneg fun _ => norm_nonneg _
  have hV0 (i) : 0 ≤ V i n ω :=
    add_nonneg (Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _)
      (mul_nonneg ((abs_nonneg _).trans ((F.bounded_base i).choose_spec 0)) hd0)
  have hs : 0 ≤ ∑ i, V i n ω := Finset.sum_nonneg fun i _ => hV0 i
  apply (pi_norm_le_iff_of_nonneg (add_nonneg hd0 hs)).mpr
  rintro (j | i)
  · apply le_trans _ (le_add_of_nonneg_right hs)
    have h := hb n ω t j
    rw [rawSourceTests_value] at h
    exact h
  · exact (rawSourcePolygon_live_error M F A hH n ω t i (F.bounded_base i).choose_spec
      (hb n ω t) (le_ciSup ((hU i).1 n ω) t)).trans (add_le_add le_rfl
        (Finset.single_le_sum (f := fun k => V k n ω) (fun k _ => hV0 k) (Finset.mem_univ i)))

end ParticleReview
