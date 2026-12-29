module

public import ParticleAdaptivePath
public import RecordCutPathMoments

/-! # Supremum moments of the adaptive record vector (G5.65 and G5.68)

The supremum in time and the maximum over marks are both taken on one
run. The common path law gives the moments for either sampling rule. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d a : ℕ} {M : Model d} {c C H : ℝ}
variable (S : AdaptiveRule M) (κ : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
include hS hc hcC

/-- Every integer moment of the uniform norm is bounded across the physical
rows. This includes repeated marks, an empty list and a singleton horizon. -/
theorem recordPathSup_integral_pow (hH : 0 ≤ H)
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) (p : ℕ) :
    let X := fun n ω => pathSup H (fun t i => S.centeredRecord n ω t (f i))
    ∃ B : ℝ, ∀ n,
      Integrable (fun ω => X n ω ^ p) (runLaw M.toSamplerData n) ∧
        (∫ ω, X n ω ^ p ∂runLaw M.toSamplerData n) ≤ B := by
  intro X
  rcases p.eq_zero_or_pos with rfl | hp
  · exact ⟨1,fun _ => by simp⟩
  have hinputs : ∃ _ : S.Envelope H, S.Selects (clippedFamily M hc hcC hH) H := by
    rcases hS with rfl | rfl
    · exact ⟨clippedEnvelope M hc hcC κ hH, clippedSelects M hc hcC κ hH⟩
    · exact ⟨oracleEnvelope M hc hcC κ hH, oracleSelects M hc hcC κ hH⟩
  obtain ⟨E,hsel⟩ := hinputs
  obtain ⟨K,_,hK⟩ := S.centeredRecord_sup_moment _ E hsel p hp hH
  let B (i) := (bf i).choose
  have hB (i) : ∀ x, |f i x| ≤ B i := (bf i).choose_spec
  refine ⟨(∑ i, K * B i)^p,fun n => ?_⟩
  let μ := runLaw M.toSamplerData n
  let U := fun i => supError H (fun ω t => S.centeredRecord n ω t (f i))
  have hm (i) : MemLp (U i) p μ := (hK n (hf i) (hB i)).1
  have hs : MemLp (∑ i, U i) p μ := by
    simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ (f := U) (fun i _ => hm i)
  have hX (ω) : 0 ≤ X n ω := Real.iSup_nonneg fun _ => norm_nonneg _
  have hx (ω) : ‖X n ω‖ ≤ (∑ i, U i) ω := by
    have hu (i) : 0 ≤ U i ω := Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
    have h0 : 0 ≤ ∑ i, U i ω := Finset.sum_nonneg fun i _ => hu i
    rw [Real.norm_of_nonneg (hX ω), Finset.sum_apply]
    refine Real.iSup_le (fun t => (pi_norm_le_iff_of_nonneg h0).mpr fun i => ?_) h0
    apply le_trans _ (Finset.single_le_sum (f := fun i => U i ω) (fun i _ => hu i) (Finset.mem_univ i))
    have h := (S.fixedRecordPath n hH (hf i) (bf i) ω).norm_coe_le_norm t
    rw [ContinuousMap.norm_eq_iSup_norm] at h
    exact h
  have hb : lpNorm (∑ i, U i) p μ ≤ ∑ i, K * B i :=
    (lpNorm_sum_le (fun i _ => hm i) (by exact_mod_cast hp : (1 : ENNReal) ≤ p)).trans
      (Finset.sum_le_sum fun i _ => (hK n (hf i) (hB i)).2)
  let V := fun ω => ContinuousMap.pi (fun i => S.fixedRecordPath n hH (hf i) (bf i) ω)
  have hv : Measurable V := continuous_pi_fixedPaths.measurable.comp
    (Measurable.of_eval fun i => S.measurable_fixedRecordPath n hH (hf i) (bf i))
  have hmeas : Measurable (X n) := by
    have he (ω) : X n ω = ‖V ω‖ := (ContinuousMap.norm_eq_iSup_norm (V ω)).symm
    rw [show X n = _ from funext he]
    exact hv.norm
  exact integral_nonneg_pow_bound hp hX
    (hs.mono' hmeas.aestronglyMeasurable (ae_of_all _ hx)) ((lpNorm_mono_real hs hx).trans hb)

/-- The continuous norm map gives convergence in distribution. The bound at
twice the requested order supplies integrability and convergence of expectations. -/
theorem recordPathSup_moments (hH : 0 ≤ H)
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (hQ : TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        S.fixedRecordPath n hH (hf i) (bf i) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure)
    (p : ℕ) :
    let X := fun n ω => pathSup H (fun t i => S.centeredRecord n ω t (f i))
    let Z := fun w : LimitPaths H (Fin a) => pathSup H (pathValue w)
    Integrable (fun w => Z w ^ p) Q.toMeasure ∧
      Tendsto (fun n => ∫ ω, X n ω ^ p ∂runLaw M.toSamplerData n) atTop
        (𝓝 (∫ w, Z w ^ p ∂Q.toMeasure)) := by
  intro X Z
  have hX : TendstoInDistribution X atTop Z (runLaw M.toSamplerData) Q.toMeasure := by
    apply (hQ.continuous_comp continuous_norm).congr
    · exact fun n => ae_of_all _ fun ω => ContinuousMap.norm_eq_iSup_norm
        (ContinuousMap.pi (fun i => S.fixedRecordPath n hH (hf i) (bf i) ω))
    · refine ae_of_all _ fun w => ?_
      change ‖w‖ = pathSup H (pathValue w)
      rw [ContinuousMap.norm_eq_iSup_norm,pathSup]
      exact iSup_congr fun t => by simp [pathValue,t.2]
  obtain ⟨B,hB⟩ := S.recordPathSup_integral_pow κ hc hcC hS hH f hf bf (p*2)
  have hp : Continuous (fun x : ℝ => x ^ p) := continuous_id.pow p
  exact integral_tendsto_of_dist_and_row_sq_bound (hX.continuous_comp hp)
    (B := B) (fun n => by simpa only [Function.comp_apply, ← pow_mul] using hB n)

end ParticleReview.AdaptiveRule
