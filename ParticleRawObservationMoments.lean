module

public import ParticleRawObservationMomentsBounds
import all ObservationSupMoments

/-! # Uniform supremum moments of the adaptive joint vectors

Take the coordinate maximum on one stream, including the endpoint H.
The polygon contracts the supremum norm. The same constant works for
both paths and all rows at each fixed integer order.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d m l : ℕ} {M : Model d} {H : ℝ} {ι : Type*} [Fintype ι]
variable (A : AdaptiveRule M) (F : Tests M m l)

theorem measurable_indexed_extended_pathSup (hH : 0 ≤ H) (i : ι → Coord m l ⊕ EvidencePart)
    (n : ℕ) :
    Measurable (fun ω => pathSup H (fun t j => A.extended F n ω t (i j))) := by
  have he (ω) := pathSup_eq_norm_coordinate_sup (fun t j => A.extended F n ω t (i j))
    ((A.finiteJumpExpansion_indexed_extended F hH i n).bounded ω)
  simp_rw [he]
  exact (Measurable.of_eval fun j => A.measurable_extended_supError F hH n (i j)).norm

theorem measurable_indexed_extended_polygon_pathSup (hH : 0 ≤ H)
    (i : ι → Coord m l ⊕ EvidencePart) (n : ℕ) :
    Measurable (fun ω => pathSup H
      (polygon H (n+2) (fun t j => A.extended F n ω t (i j)))) := by
  let W := fun ω t j => A.extended F n ω t (i j)
  have he (ω) : pathSup H (polygon H (n+2) (W ω)) =
      ‖polygonPath (by omega : 0 < n+2) H (W ω)‖ :=
    (ContinuousMap.norm_eq_iSup_norm (polygonPath (by omega : 0 < n+2) H (W ω))).symm
  change Measurable (fun ω => pathSup H (polygon H (n+2) (W ω)))
  simp_rw [he]
  exact (measurable_polygonPath (by omega : 0 < n+2) W
    (fun t ht j => (measurable_pi_apply j).comp
      ((A.finiteJumpExpansion_indexed_extended F hH i n).measurable_value ⟨t,ht⟩))).norm

theorem measurable_scaled_pathSup (hH : 0 ≤ H) (n : ℕ) :
    Measurable (fun ω => pathSup H (A.scaled F n ω)) :=
  A.measurable_indexed_extended_pathSup F hH Sum.inl n

theorem measurable_scaled_polygon_pathSup (hH : 0 ≤ H) (n : ℕ) :
    Measurable (fun ω => pathSup H (polygon H (n+2) (A.scaled F n ω))) :=
  A.measurable_indexed_extended_polygon_pathSup F hH Sum.inl n

theorem measurable_extended_pathSup (hH : 0 ≤ H) (n : ℕ) :
    Measurable (fun ω => pathSup H (A.extended F n ω)) :=
  A.measurable_indexed_extended_pathSup F hH id n

/-- G5.65, with arbitrary selections, repetitions and the empty vector allowed. -/
theorem indexed_extended_pathSup_moment_order (hH : 0 ≤ H) (hfloor : A.FloorMoments H)
    (i : ι → Coord m l ⊕ EvidencePart) (p : ℕ) (hp : 0 < p) :
    let W := fun n ω t j => A.extended F n ω t (i j)
    let X := fun n ω => pathSup H (W n ω)
    let Y := fun n ω => pathSup H (polygon H (n+2) (W n ω))
    ∃ C : ℝ, ∀ n,
      MemLp (X n) p (runLaw M.toSamplerData n) ∧ lpNorm (X n) p (runLaw M.toSamplerData n) ≤ C ∧
      MemLp (Y n) p (runLaw M.toSamplerData n) ∧ lpNorm (Y n) p (runLaw M.toSamplerData n) ≤ C := by
  intro W X Y
  choose B hB using fun j => A.extended_sup_moment_order F hH hfloor (i j) p hp
  refine ⟨∑ j, B j, fun n => ?_⟩
  let μ := runLaw M.toSamplerData n
  let U := fun j => supError H (fun ω t => W n ω t j)
  have hm (j) : MemLp (U j) p μ := (hB j n).1
  have hs : MemLp (∑ j, U j) p μ := by
    simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ (f := U) (fun j _ => hm j)
  have hj := A.finiteJumpExpansion_indexed_extended F hH i n
  have hx (ω) : ‖X n ω‖ ≤ (∑ j, U j) ω := by
    have he : X n ω = ‖fun j => U j ω‖ := pathSup_eq_norm_coordinate_sup (W n ω) (hj.bounded ω)
    have hu (j) : 0 ≤ U j ω := Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
    rw [he,norm_norm,Finset.sum_apply]
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => hu j)).mpr fun j => ?_
    rw [Real.norm_of_nonneg (hu j)]
    exact Finset.single_le_sum (fun k _ => hu k) (Finset.mem_univ j)
  have hy (ω) : ‖Y n ω‖ ≤ (∑ j, U j) ω := by
    have hn : 0 ≤ Y n ω := Real.iSup_nonneg fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg hn]
    exact (pathSup_polygon_le (by omega : 0 < n+2) (W n ω)
      (hj.bounded ω)).trans ((le_abs_self _).trans (hx ω))
  have hb : lpNorm (∑ j, U j) p μ ≤ ∑ j, B j :=
    (lpNorm_sum_le (fun j _ => hm j) (by exact_mod_cast hp : (1 : ENNReal) ≤ p)).trans
      (Finset.sum_le_sum fun j _ => (hB j n).2)
  exact ⟨hs.mono' (A.measurable_indexed_extended_pathSup F hH i n).aestronglyMeasurable
      (ae_of_all _ hx), (lpNorm_mono_real hs hx).trans hb,
    hs.mono' (A.measurable_indexed_extended_polygon_pathSup F hH i n).aestronglyMeasurable
      (ae_of_all _ hy), (lpNorm_mono_real hs hy).trans hb⟩

theorem indexed_extended_sup_integral (hH : 0 ≤ H) (hfloor : A.FloorMoments H)
    (i : ι → Coord m l ⊕ EvidencePart) (p : ℕ) :
    let W := fun n ω t j => A.extended F n ω t (i j)
    let X := fun n ω => pathSup H (W n ω)
    let Y := fun n ω => pathSup H (polygon H (n+2) (W n ω))
    ∃ B : ℝ, ∀ n,
      (Integrable (fun ω => X n ω ^ p) (runLaw M.toSamplerData n) ∧
        (∫ ω, X n ω ^ p ∂runLaw M.toSamplerData n) ≤ B) ∧
      (Integrable (fun ω => Y n ω ^ p) (runLaw M.toSamplerData n) ∧
        (∫ ω, Y n ω ^ p ∂runLaw M.toSamplerData n) ≤ B) := by
  intro W X Y
  rcases p.eq_zero_or_pos with rfl | hp
  · exact ⟨1, fun n => by simp⟩
  obtain ⟨C,hC⟩ := A.indexed_extended_pathSup_moment_order F hH hfloor i p hp
  refine ⟨C ^ p, fun n => ?_⟩
  obtain ⟨hm,hx,hm',hy⟩ := hC n
  exact ⟨integral_nonneg_pow_bound hp (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hm hx,
    integral_nonneg_pow_bound hp (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hm' hy⟩

theorem scaled_pathSup_moment_order (hH : 0 ≤ H) (hfloor : A.FloorMoments H)
    (p : ℕ) (hp : 0 < p) :
    let X := fun n ω => pathSup H (A.scaled F n ω)
    let Y := fun n ω => pathSup H (polygon H (n+2) (A.scaled F n ω))
    ∃ C : ℝ, ∀ n,
      MemLp (X n) p (runLaw M.toSamplerData n) ∧ lpNorm (X n) p (runLaw M.toSamplerData n) ≤ C ∧
      MemLp (Y n) p (runLaw M.toSamplerData n) ∧ lpNorm (Y n) p (runLaw M.toSamplerData n) ≤ C :=
  A.indexed_extended_pathSup_moment_order F hH hfloor Sum.inl p hp

theorem scaled_sup_integral (hH : 0 ≤ H) (hfloor : A.FloorMoments H) (p : ℕ) :
    let X := fun n ω => pathSup H (A.scaled F n ω)
    let Y := fun n ω => pathSup H (polygon H (n+2) (A.scaled F n ω))
    ∃ B : ℝ, ∀ n,
      (Integrable (fun ω => X n ω ^ p) (runLaw M.toSamplerData n) ∧
        (∫ ω, X n ω ^ p ∂runLaw M.toSamplerData n) ≤ B) ∧
      (Integrable (fun ω => Y n ω ^ p) (runLaw M.toSamplerData n) ∧
        (∫ ω, Y n ω ^ p ∂runLaw M.toSamplerData n) ≤ B) :=
  A.indexed_extended_sup_integral F hH hfloor Sum.inl p

theorem extended_pathSup_moment_order (hH : 0 ≤ H) (hfloor : A.FloorMoments H)
    (p : ℕ) (hp : 0 < p) :
    let X := fun n ω => pathSup H (A.extended F n ω)
    let Y := fun n ω => pathSup H (polygon H (n+2) (A.extended F n ω))
    ∃ C : ℝ, ∀ n,
      MemLp (X n) p (runLaw M.toSamplerData n) ∧ lpNorm (X n) p (runLaw M.toSamplerData n) ≤ C ∧
      MemLp (Y n) p (runLaw M.toSamplerData n) ∧ lpNorm (Y n) p (runLaw M.toSamplerData n) ≤ C :=
  A.indexed_extended_pathSup_moment_order F hH hfloor id p hp

theorem extended_sup_integral (hH : 0 ≤ H) (hfloor : A.FloorMoments H) (p : ℕ) :
    let X := fun n ω => pathSup H (A.extended F n ω)
    let Y := fun n ω => pathSup H (polygon H (n+2) (A.extended F n ω))
    ∃ B : ℝ, ∀ n,
      (Integrable (fun ω => X n ω ^ p) (runLaw M.toSamplerData n) ∧
        (∫ ω, X n ω ^ p ∂runLaw M.toSamplerData n) ≤ B) ∧
      (Integrable (fun ω => Y n ω ^ p) (runLaw M.toSamplerData n) ∧
        (∫ ω, Y n ω ^ p ∂runLaw M.toSamplerData n) ≤ B) :=
  A.indexed_extended_sup_integral F hH hfloor id p

end ParticleReview.AdaptiveRule
