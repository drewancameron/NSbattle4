module

public import ParticleAdaptiveLiveStrip
public import ParticleAdaptiveLiveInterior
public import ParticleAdaptiveLiveGridExpansion

/-! # Uniform adaptive live comparison on bounded references (G5.41)

The cutoff and every moving cut are evaluated on the same row. Only
boundedness of the trace enters the incoming estimate. The interior uses
continuity on compact mass intervals, including the final observation.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Real Filter
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M) {H : ℝ}

/-- Both bounded reference algorithms have the same live comparison with
their own record at the deterministic cut, on the closed horizon. -/
theorem liveComparison (κ : ℝ) {c C : ℝ} (hc : 0 < c)
    (hcC : c ≤ C) (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ) (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    UniformRowL2 M H (fun n => S.liveResidual n f) := by
  let μ := runLaw M.toSamplerData
  let E n := supError H (S.liveResidual n f)
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  have hm n : Measurable (E n) := (S.liveResidual_sup n hH hf hB).1
  have hn n ω : 0 ≤ E n ω := Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
  refine ⟨fun n ω => ⟨E n ω,forall_mem_range.mpr fun t =>
    (S.liveResidual_sup n hH hf hB).2 ω t t.2⟩,fun n => ?_,?_⟩
  · obtain ⟨R,hR⟩ := S.liveResidual_row_bound n H hf.measurable hB
    exact MemLp.of_bound (hm n).aestronglyMeasurable R (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hn n ω)]
      exact ciSup_le (hR ω))
  change Tendsto (fun n => lpNorm (E n) 2 (μ n)) atTop (𝓝 0)
  rcases hH.eq_or_lt with h | h
  · subst H
    have hz (n) : E n = 0 := by
      funext ω
      have he (t : ClockInterval 0) : S.liveResidual n f ω t = 0 := by
        rw [le_antisymm t.2.2 t.2.1,S.liveResidual_zero]
      simp only [E,supError,he,abs_zero,ciSup_const,Pi.zero_apply]
    simp [hz]
  obtain ⟨env,hsel⟩ := S.movingCut_inputs κ hc hcC hS h.le
  obtain ⟨A,hA0,⟨hA,hAlim⟩,herr⟩ := S.liveCompanion_shell_comparison env hsel h.le hf.measurable hB
  have hb : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  let K := exp H * (2*B)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hthird : 0 < ε/3 := by positivity
  have hsmall := S.scaledCurrentCutoffGrid_incoming_lpNorm κ hc hcC hS
    (show 0 < (ε/3)/(K+1) by positivity)
  have pos : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η := self_mem_nhdsWithin
  have small : ∀ᶠ η in 𝓝[>] (0:ℝ), η < H := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)
  obtain ⟨η,hη,hηH,hηn⟩ := (pos.and (small.and hsmall)).exists
  have hp : 0 < η := hη
  have hpH : η ≤ H := le_of_lt hηH
  have hQ n : MemLp (S.scaledCurrentCutoffGrid n η) 2 (μ n) := by
    obtain ⟨envη,hselη⟩ := S.movingCut_inputs κ hc hcC hS hp.le
    obtain ⟨_,_,hq⟩ := S.scaledCurrentCutoff_moments_order _ envη hselη 2 (by decide) hp.le
    exact (hq n).2.2.1
  filter_upwards [hAlim.eventually_lt_const hthird, hηn,
    S.gridTraceResidual_interior_envelope _ env hsel hp hpH hf hB hthird] with n han hqn hdn
  obtain ⟨D,hD,hDn,hD0,hd⟩ := hdn
  let Q := S.scaledCurrentCutoffGrid n η
  let U := A n + K • Q
  have hu : MemLp U 2 (μ n) := (hA n).add ((hQ n).const_smul K)
  have hup (ω) : ‖E n ω‖ ≤ (U + D) ω := by
    rw [Real.norm_of_nonneg (hn n ω)]
    apply ciSup_le
    intro t
    change |S.liveResidual n f ω t| ≤ A n ω + K * Q ω + D ω
    have hQ0 := S.scaledCurrentCutoffGrid_nonneg n η ω
    rcases t.2.1.eq_or_lt with ht | ht
    · rw [← ht, liveResidual_zero, abs_zero]
      exact add_nonneg (add_nonneg (hA0 ..) (mul_nonneg hK hQ0)) (hD0 _)
    have he := herr n ω t ⟨ht,t.2.2⟩
    have htri := (abs_sub_le (S.liveResidual n f ω t)
      (gridTraceResidual M n ((completed n t:ℝ)/population n) (S.currentMass n ω (completed n t))
        (tau M (r t) f) f) 0)
    simp only [sub_zero] at htri
    apply htri.trans
    rcases le_total (t:ℝ) η with hs | hs
    · have hl := S.abs_gridTraceResidual_on_prefix n ω ⟨ht,hs⟩ hf.measurable hB
      have hk : exp η * (2*B) ≤ K := mul_le_mul_of_nonneg_right (exp_le_exp.mpr hpH) (by positivity)
      exact ((add_le_add he (hl.trans (mul_le_mul_of_nonneg_right hk hQ0))).trans
        (le_add_of_nonneg_right (hD0 _)))
    · exact (add_le_add he (hd ω t ⟨hs,t.2.2⟩)).trans
        (add_le_add (le_add_of_nonneg_right (mul_nonneg hK hQ0)) le_rfl)
  have hz : K * lpNorm Q 2 (μ n) ≤ ε/3 := by
    calc
      _ ≤ (K+1) * ((ε/3)/(K+1)) := mul_le_mul (by linarith) hqn lpNorm_nonneg (by positivity)
      _ = _ := by field_simp
  rw [Real.dist_eq,sub_zero,abs_of_nonneg lpNorm_nonneg]
  have hh := (lpNorm_mono_real (hu.add hD) hup).trans (lpNorm_add_le hu (by norm_num))
  have hh' : lpNorm U 2 (μ n) ≤ lpNorm (A n) 2 (μ n) + K * lpNorm Q 2 (μ n) := by
    apply (lpNorm_add_le (hA n) (by norm_num)).trans_eq
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hK]
  linarith

end ParticleReview.AdaptiveRule
