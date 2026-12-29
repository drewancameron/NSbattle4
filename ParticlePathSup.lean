module

public import ParticlePathPolygon
public import RecordCutSupBounds

/-! # G5.65 for vectors on one scheduled row

The coordinate hypotheses concern suprema over the whole closed interval.
A finite sum bounds both vector suprema even for the empty vector. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d a : ℕ} {M : Model d} {H : ℝ}
    {W : ∀ n, Noise M.toSamplerData n → ℝ → Fin a → ℝ}

def CoordinateBounds (M : Model d) (H : ℝ)
    (W : ∀ n, Noise M.toSamplerData n → ℝ → Fin a → ℝ) : Prop :=
  ∀ i (p : ℕ), 0 < p → ∃ C : ℝ, ∀ n,
    let X := supError H (fun ω t => W n ω t i)
    MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ C

namespace PathInput
variable (h : PathInput M H W)
include h

theorem measurable_sup (n : ℕ) : Measurable (fun ω => pathSup H (W n ω)) := by
  let e := fun ω t => ‖W n ω t‖
  have he : (fun ω => pathSup H (W n ω)) = supError H e := by
    funext ω
    simp only [supError,e,abs_norm,pathSup]
  rw [he]
  apply measurable_supError_of_right h.hB
  · exact fun t ht => ((h.jumps n).measurable_value ⟨t,ht⟩).norm
  · exact fun ω t ht => (continuousWithinAt_pi.mpr (h.right n ω t ht)).norm
  · intro ω
    obtain ⟨B,hB⟩ := (h.jumps n).bounded ω
    exact ⟨B,fun t ht => (abs_norm _).le.trans (hB (mem_range_self (⟨t,ht⟩ : ClockInterval H)))⟩

theorem measurable_polygon_sup (n : ℕ) :
    Measurable (fun ω => pathSup H (polygon H (n+2) (W n ω))) := by
  have he (ω) : pathSup H (polygon H (n+2) (W n ω)) = ‖pathPolygon W H n ω‖ :=
    (ContinuousMap.norm_eq_iSup_norm (pathPolygon W H n ω)).symm
  simp_rw [he]
  exact (h.measurable_polygon n).norm

/-- One bound for each positive integer order on both versions. -/
theorem sup_moment (hmom : CoordinateBounds M H W) (p : ℕ) (hp : 0 < p) :
    let X := fun n ω => pathSup H (W n ω)
    let Y := fun n ω => pathSup H (polygon H (n+2) (W n ω))
    ∃ C : ℝ, ∀ n,
      MemLp (X n) p (runLaw M.toSamplerData n) ∧ lpNorm (X n) p (runLaw M.toSamplerData n) ≤ C ∧
      MemLp (Y n) p (runLaw M.toSamplerData n) ∧ lpNorm (Y n) p (runLaw M.toSamplerData n) ≤ C := by
  intro X Y
  choose B hB using fun i => hmom i p hp
  refine ⟨∑ i, B i, fun n => ?_⟩
  let μ := runLaw M.toSamplerData n
  let U := fun i => supError H (fun ω t => W n ω t i)
  have hm (i) : MemLp (U i) p μ := (hB i n).1
  have hs : MemLp (∑ i, U i) p μ := by
    simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ (f := U) (fun i _ => hm i)
  have hx (ω) : ‖X n ω‖ ≤ (∑ i, U i) ω := by
    have hu (i) : 0 ≤ U i ω := Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
    have h0 : 0 ≤ ∑ i, U i ω := Finset.sum_nonneg fun i _ => hu i
    have hn : 0 ≤ X n ω := Real.iSup_nonneg fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg hn, Finset.sum_apply]
    refine Real.iSup_le (fun t => (pi_norm_le_iff_of_nonneg h0).mpr fun i => ?_) h0
    apply le_trans _ (Finset.single_le_sum (f := fun i => U i ω) (fun i _ => hu i) (Finset.mem_univ i))
    exact le_ciSup (f := fun s : ClockInterval H => |W n ω s i|)
      ⟨_,forall_mem_range.mpr ((h.bound n i).choose_spec ω)⟩ t
  have hy (ω) : ‖Y n ω‖ ≤ (∑ i, U i) ω := by
    have hn : 0 ≤ Y n ω := Real.iSup_nonneg fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg hn]
    exact (pathSup_polygon_le (by omega : 0 < n+2) (W n ω)
      ((h.jumps n).bounded ω)).trans ((le_abs_self _).trans (hx ω))
  have hb : lpNorm (∑ i, U i) p μ ≤ ∑ i, B i :=
    (lpNorm_sum_le (fun i _ => hm i) (by exact_mod_cast hp : (1 : ENNReal) ≤ p)).trans
      (Finset.sum_le_sum fun i _ => (hB i n).2)
  exact ⟨hs.mono' (h.measurable_sup n).aestronglyMeasurable
      (ae_of_all _ hx), (lpNorm_mono_real hs hx).trans hb,
    hs.mono' (h.measurable_polygon_sup n).aestronglyMeasurable
      (ae_of_all _ hy), (lpNorm_mono_real hs hy).trans hb⟩

/-- G5.65, including integrability on every row. -/
theorem sup_integral (hmom : CoordinateBounds M H W) (p : ℕ) :
    let X := fun n ω => pathSup H (W n ω)
    let Y := fun n ω => pathSup H (polygon H (n+2) (W n ω))
    ∃ B : ℝ, ∀ n,
      (Integrable (fun ω => X n ω ^ p) (runLaw M.toSamplerData n) ∧
        (∫ ω, X n ω ^ p ∂runLaw M.toSamplerData n) ≤ B) ∧
      (Integrable (fun ω => Y n ω ^ p) (runLaw M.toSamplerData n) ∧
        (∫ ω, Y n ω ^ p ∂runLaw M.toSamplerData n) ≤ B) := by
  intro X Y
  rcases p.eq_zero_or_pos with rfl | hp
  · exact ⟨1, fun n => by simp⟩
  obtain ⟨C,hC⟩ := h.sup_moment hmom p hp
  refine ⟨C ^ p, fun n => ?_⟩
  obtain ⟨hm,hx,hm',hy⟩ := hC n
  exact ⟨integral_nonneg_pow_bound hp (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hm hx,
    integral_nonneg_pow_bound hp (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hm' hy⟩

end PathInput
end ParticleReview
