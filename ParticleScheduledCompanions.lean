module

public import ParticleLiveIncoming
public import ParticleLiveInterior
public import ParticleLiveExpansion

/-! # Uniform live comparison on the physical rows (G5.41) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling.RefreshSchedule
variable {d m l : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

/-- The supremum is taken on the closed horizon before the second moment,
under the original sampler law for each population. -/
theorem live_companion (hrev : S.Reversible) (F : RefreshTests M S.moves m l) (hH : 0 ≤ H) (i : Fin l) :
    VanishesInL2 M H (fun n ω t =>
      S.fluctuation F n ω t (.live i) - S.correctedCut F n ω t i) := by
  rcases hH.eq_or_lt with h | h
  · subst H
    have hz (n) (ω : Noise M.toSamplerData n) :
        supError 0 (fun ω t => S.fluctuation F n ω t (.live i) - S.correctedCut F n ω t i) ω = 0 := by
      let : Nonempty (ClockInterval 0) := ⟨⟨0,le_rfl,le_rfl⟩⟩
      have he (t : ClockInterval 0) : S.fluctuation F n ω t (.live i) - S.correctedCut F n ω t i = 0 := by
        rw [le_antisymm t.2.2 t.2.1,S.fluctuation_live_sub_correctedCut_zero]
      simp only [supError,he,abs_zero,ciSup_const]
    simp [VanishesInL2,errorNorm,hz]
  let μ := runLaw M.toSamplerData
  let E n := supError H (fun ω t => S.fluctuation F n ω t (.live i) - S.correctedCut F n ω t i)
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,h.le⟩⟩
  have hm n : Measurable (E n) := S.measurable_sup_live_companion F n h.le i
  have hn n ω : 0 ≤ E n ω := Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
  refine ⟨fun n => ?_, ?_⟩
  · obtain ⟨C,hC⟩ := S.live_companion_row_bound F n H i
    have hh : MemLp (E n) 2 (μ n) :=
      MemLp.of_bound (hm n).aestronglyMeasurable C (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (hn n ω)]
        exact ciSup_le (hC ω))
    exact hh.integrable_sq
  · change Tendsto (fun n => (∫ ω, E n ω ^ 2 ∂μ n) ^ ((2:ℝ)⁻¹)) atTop (𝓝 0)
    have he n : (∫ ω, E n ω ^ 2 ∂μ n) ^ ((2:ℝ)⁻¹) = lpNorm (E n) 2 (μ n) := by
      rw [← lpNorm_two_sq_eq_integral_sq _ (hm n)]
      exact Real.pow_rpow_inv_natCast lpNorm_nonneg (by decide : (2:ℕ) ≠ 0)
    simp_rw [he]
    obtain ⟨A,hA0,hA,hAlim,herr⟩ := S.liveCompanion_shell_comparison hrev F i h.le
    obtain ⟨B,hB⟩ := F.bounded_base i
    have hb : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    let K := exp H * (2*B)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hthird : 0 < ε/3 := by positivity
    have hsmall := S.scaledCurrentCutoffGrid_incoming_lpNorm hrev F
      (show 0 < (ε/3)/(K+1) by positivity)
    have pos : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η := self_mem_nhdsWithin
    have small : ∀ᶠ η in 𝓝[>] (0:ℝ), η < H := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)
    obtain ⟨η,hη,hηH,hηn⟩ := (pos.and (small.and hsmall)).exists
    have hp : 0 < η := hη
    have hpH : η ≤ H := le_of_lt hηH
    have hQ n : MemLp (S.scaledCurrentCutoffGrid n η) 2 (μ n) := by
      obtain ⟨_,_,hq⟩ := S.scaledCurrentCutoff_moments_order hrev 2 (by decide) hp.le
      exact (hq n).2.2.1
    filter_upwards [hAlim.eventually_lt_const hthird, hηn,
      S.gridTraceResidual_interior_envelope hrev hp hpH (F.continuous_base i) hB hthird] with n han hqn hdn
    obtain ⟨D,hD,hDn,hD0,hd⟩ := hdn
    let Q := S.scaledCurrentCutoffGrid n η
    let U := A n + K • Q
    have hu : MemLp U 2 (μ n) := (hA n).add ((hQ n).const_smul K)
    have hup (ω) : ‖E n ω‖ ≤ (U + D) ω := by
      rw [Real.norm_of_nonneg (hn n ω)]
      apply ciSup_le
      intro t
      change |_ - _| ≤ A n ω + K * Q ω + D ω
      have hQ0 := S.scaledCurrentCutoffGrid_nonneg n η ω
      rcases t.2.1.eq_or_lt with ht | ht
      · rw [← ht, fluctuation_live_sub_correctedCut_zero, abs_zero]
        exact add_nonneg (add_nonneg (hA0 ..) (mul_nonneg hK hQ0)) (hD0 _)
      have he := herr n ω t ⟨ht,t.2.2⟩
      have htri := (abs_sub_le (S.fluctuation F n ω t (.live i) - S.correctedCut F n ω t i)
        (gridTraceResidual M n ((completed n t:ℝ)/population n) (S.currentMass n ω (completed n t))
          (tau M (r t) (F.base i)) (F.base i)) 0)
      simp only [sub_zero] at htri
      apply htri.trans
      rcases le_total (t:ℝ) η with hs | hs
      · have hl := S.abs_gridTraceResidual_on_prefix n ω ⟨ht,hs⟩ (F.continuous_base i).measurable hB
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

end NestedSampling.RefreshSchedule

open NestedSampling
namespace ParticleReview

/-- Live means, both masses, both clocks and the Taylor remainder on the scheduled row.
All errors use the time supremum before the row norm. -/
theorem scheduledCompanions {d m l : ℕ} {M : Model d} (S : RefreshSchedule M)
    (hrev : S.Reversible) (F : RefreshTests M S.moves m l) {H : ℝ} (hH : 0 ≤ H) :
    S.CompanionEstimates F H :=
  ⟨S.live_companion hrev F hH, scheduled_mass S hrev F hH, scheduled_clock S hrev F hH,
    scheduled_taylor S hrev F hH⟩

end ParticleReview
