module

public import ParticleAdaptiveCutPath
public import RecordCutPathMoments

/-! # Joint time modulus and all integer supremum bounds (G5.30 and G5.65)

The maximum over the finite list is taken on one run. The same envelope
dominates the raw vector and the polygon, also for the empty list. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d a : ℕ} {M : Model d} {H c C : ℝ}
variable (S : AdaptiveRule M) (κ : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
    (F : Fin a → RecordCutTest d)

theorem measurable_recordCut_raw_pathSup (hH : 0 ≤ H) (n : ℕ) :
    Measurable (fun ω => pathSup H (S.recordCutValue F n ω)) := by
  let e := fun ω t => ‖S.recordCutValue F n ω t‖
  have he : (fun ω => pathSup H (S.recordCutValue F n ω)) = supError H e := by
    funext ω
    simp only [supError,e,abs_norm,pathSup]
  rw [he]
  apply measurable_supError_of_right hH
  · exact fun t _ => (Measurable.of_eval (S.measurable_recordCutValue F n t)).norm
  · exact fun ω t ht => (continuousWithinAt_pi.mpr
      (fun i => S.continuousWithinAt_recordCutValue F n ω i t ht.1)).norm
  · intro ω
    obtain ⟨B,hB⟩ := (S.finiteJumpExpansion_recordCut F hH n).bounded ω
    exact ⟨B,fun t ht => (abs_norm _).le.trans (hB (mem_range_self (⟨t,ht⟩ : ClockInterval H)))⟩

theorem measurable_recordCut_polygon_pathSup (H : ℝ) (n : ℕ) :
    Measurable (fun ω => pathSup H (S.recordCutPolygon F H n ω)) := by
  have he (ω) : pathSup H (S.recordCutPolygon F H n ω) = ‖S.recordCutPolygonPath F H n ω‖ :=
    (ContinuousMap.norm_eq_iSup_norm (S.recordCutPolygonPath F H n ω)).symm
  simp_rw [he]
  exact (S.measurable_recordCutPolygonPath F H n).norm

include hc hcC hS

/-- G5.30 jointly for the list, using the strict time radius. -/
theorem recordCut_vectorTimeModulus_lpNorm (hH : 0 ≤ H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      let X := fun ω => vectorTimeModulus H (S.recordCutValue F n ω) δ
      MemLp X 2 (runLaw M.toSamplerData n) ∧ lpNorm X 2 (runLaw M.toSamplerData n) ≤ ε := by
  have hpos : 0 < (a:ℝ)+1 := by positivity
  filter_upwards [eventually_all.mpr (fun i =>
    S.recordCut_raw_modulus_lpNorm κ hc hcC hS F hH i (div_pos hε hpos))] with δ hδ
  filter_upwards [eventually_all.mpr hδ] with n hn
  intro X
  let U (i) := fun ω => timeModulus (fun t : ClockInterval H => S.recordCutValue F n ω t i) δ
  have hu (i ω) : 0 ≤ U i ω := timeModulus_nonneg
    ⟨_,(S.recordCut_raw_bound F n H i).choose_spec ω⟩ _
  have hm (i) : MemLp (U i) 2 (runLaw M.toSamplerData n) := (hn i).1
  have hx : Measurable X := Measurable.iSup fun i =>
    measurable_timeModulus_of_right hH (e := fun ω t => S.recordCutValue F n ω t i)
      (fun t _ => S.measurable_recordCutValue F n t i)
      (fun ω t ht => S.continuousWithinAt_recordCutValue F n ω i t ht.1)
      (fun ω => ⟨_,fun t ht => (S.recordCut_raw_bound F n H i).choose_spec ω ⟨t,ht⟩⟩) δ
  have hd (ω) : ‖X ω‖ ≤ (∑ i, U i) ω := by
    have h0 : 0 ≤ X ω := Real.iSup_nonneg fun i => hu i ω
    rw [Real.norm_of_nonneg h0,Finset.sum_apply]
    exact Real.iSup_le (fun i => Finset.single_le_sum (f := fun i => U i ω)
      (fun j _ => hu j ω) (Finset.mem_univ i)) (Finset.sum_nonneg fun j _ => hu j ω)
  have hs : MemLp (∑ i, U i) 2 (runLaw M.toSamplerData n) := by
    simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ (f := U) (fun i _ => hm i)
  refine ⟨hs.mono' hx.aestronglyMeasurable (ae_of_all _ hd), (lpNorm_mono_real hs hd).trans ?_⟩
  refine (lpNorm_sum_le (f := U) (fun i _ => hm i) (by norm_num)).trans
    ((Finset.sum_le_sum (fun i _ => (hn i).2)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (div_pos hε hpos).le).trans_eq (mul_div_cancel₀ _ hpos.ne')

/-- One bound for each positive integer order on both versions. -/
theorem recordCut_pathSup_moment_order (hH : 0 ≤ H) (p : ℕ) (hp : 0 < p) :
    let X := fun n ω => pathSup H (S.recordCutValue F n ω)
    let Y := fun n ω => pathSup H (S.recordCutPolygon F H n ω)
    ∃ C : ℝ, ∀ n,
      MemLp (X n) p (runLaw M.toSamplerData n) ∧ lpNorm (X n) p (runLaw M.toSamplerData n) ≤ C ∧
      MemLp (Y n) p (runLaw M.toSamplerData n) ∧ lpNorm (Y n) p (runLaw M.toSamplerData n) ≤ C := by
  intro X Y
  choose B hB using fun i => S.recordCut_sup_moment_order κ hc hcC hS F hH i p hp
  refine ⟨∑ i, B i, fun n => ?_⟩
  let μ := runLaw M.toSamplerData n
  let U := fun i => supError H (fun ω t => S.recordCutValue F n ω t i)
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
    exact le_ciSup (f := fun s : ClockInterval H => |S.recordCutValue F n ω s i|)
      ⟨_,forall_mem_range.mpr ((S.recordCut_raw_bound F n H i).choose_spec ω)⟩ t
  have hy (ω) : ‖Y n ω‖ ≤ (∑ i, U i) ω := by
    have hn : 0 ≤ Y n ω := Real.iSup_nonneg fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg hn]
    exact (pathSup_polygon_le (by omega : 0 < n+2) (S.recordCutValue F n ω)
      ((S.finiteJumpExpansion_recordCut F hH n).bounded ω)).trans ((le_abs_self _).trans (hx ω))
  have hb : lpNorm (∑ i, U i) p μ ≤ ∑ i, B i :=
    (lpNorm_sum_le (fun i _ => hm i) (by exact_mod_cast hp : (1 : ENNReal) ≤ p)).trans
      (Finset.sum_le_sum fun i _ => (hB i n).2)
  exact ⟨hs.mono' (S.measurable_recordCut_raw_pathSup F hH n).aestronglyMeasurable
      (ae_of_all _ hx), (lpNorm_mono_real hs hx).trans hb,
    hs.mono' (S.measurable_recordCut_polygon_pathSup F H n).aestronglyMeasurable
      (ae_of_all _ hy), (lpNorm_mono_real hs hy).trans hb⟩

/-- G5.65, including integrability on every row. -/
theorem recordCut_pathSup_integral_pow (hH : 0 ≤ H) (p : ℕ) :
    let X := fun n ω => pathSup H (S.recordCutValue F n ω)
    let Y := fun n ω => pathSup H (S.recordCutPolygon F H n ω)
    ∃ B : ℝ, ∀ n,
      (Integrable (fun ω => X n ω ^ p) (runLaw M.toSamplerData n) ∧
        (∫ ω, X n ω ^ p ∂runLaw M.toSamplerData n) ≤ B) ∧
      (Integrable (fun ω => Y n ω ^ p) (runLaw M.toSamplerData n) ∧
        (∫ ω, Y n ω ^ p ∂runLaw M.toSamplerData n) ≤ B) := by
  intro X Y
  rcases p.eq_zero_or_pos with rfl | hp
  · exact ⟨1, fun n => by simp⟩
  obtain ⟨C,hC⟩ := S.recordCut_pathSup_moment_order κ hc hcC hS F hH p hp
  refine ⟨C ^ p, fun n => ?_⟩
  obtain ⟨hm,hx,hm',hy⟩ := hC n
  exact ⟨integral_nonneg_pow_bound hp (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hm hx,
    integral_nonneg_pow_bound hp (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hm' hy⟩

end ParticleReview.AdaptiveRule
