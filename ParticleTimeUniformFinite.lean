module

public import ParticleTimeMatch
import ParticleFineExample

/-! # Matching the sampling and fitted laws at a positive mesh ratio

On the population power scale the Gaussian coefficient remains one in
the critical dimension and tends to zero in higher dimensions. The three
deterministic inputs therefore approach the mesh endpoint parameter.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Filter Set Topology
namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ}

/-- Limit of the finite-row Gaussian coordinate. The coefficient is allowed
to be nonzero on every finite row above the critical dimension. -/
theorem finite_gaussian_limit (M : Model d) (hdim : 4*M.b ≤ (d:ℝ))
    {w : ℕ → ℝ} {W : ℝ} (hw : Tendsto w atTop (𝓝 W)) :
    Tendsto (fun n => (population n)^peakExponent M / Real.sqrt (population n) * w n)
      atTop (𝓝 (if (d:ℝ) = 4*M.b then W else 0)) := by
  have hn (n : ℕ) : 0 < population n := by unfold population; positivity
  by_cases hc : (d:ℝ) = 4*M.b
  · have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
    have hp : peakExponent M = 1/2 := (div_eq_iff hd.ne').mpr (by linarith only [hc])
    rw [ite_eq_left hc]
    refine hw.congr fun n => ?_
    rw [hp, ← Real.sqrt_eq_rpow, div_self (Real.sqrt_pos.mpr (hn n)).ne', one_mul]
  · have hp := peakExponent_lt_half M (lt_of_le_of_ne hdim (Ne.symm hc))
    have hN : Tendsto population atTop atTop :=
      tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
    have hpow : Tendsto (fun n => (population n)^peakExponent M / Real.sqrt (population n))
        atTop (𝓝 0) := by
      refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp hN).congr fun n => ?_
      rw [Function.comp_apply, neg_sub, Real.rpow_sub (hn n), Real.sqrt_eq_rpow]
    simpa only [ite_eq_right hc, zero_mul] using hpow.mul hw

/-- For a positive limiting mesh ratio, use the unmodified population
power scale for the true error and the fitted table. -/
theorem match_finite (M : Model d) {x : Point d} {δ t : ℕ → ℝ}
    (hx : M.V x = 0) (h : Regime M δ t) {ρ : ℝ} (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) : Match M x δ t := by
  obtain ⟨hδ,_,ht,hdim⟩ := h
  refine ⟨fun _ => 1,meshEndpointLaw M x hr,fun _ => one_pos,
    meshEndpointLaw_atomless M x hr hdim,?_,?_⟩
  · simpa only [one_mul,error] using mesh_time_law M hx hδ hr hρ ht hdim
  intro u v w hu hv hw
  have hm : Tendsto (fun n => (u n).val) atTop (𝓝 (ρ * M.evidence)) := by
    refine (hρ.mul hu).congr fun n => ?_
    have hpos := mul_pos (show 0 < population n by unfold population; positivity) (hδ n)
    exact mul_div_cancel₀ _ hpos.ne'
  let z (n : ℕ) := (Real.log (u n).val, v n,
    (population n)^peakExponent M / Real.sqrt (population n) * w n)
  have hz : Tendsto z atTop (𝓝 (timeFitParameter M x ρ)) :=
    (hm.log (meshMass_pos M hr).ne').prodMk_nhds
      (hv.prodMk_nhds (finite_gaussian_limit M hdim hw))
  have hl : Tendsto (fun n => meshFitLaw M (z n)) atTop (𝓝 (meshEndpointLaw M x hr)) := by
    rw [← timeFitLaw_endpoint M x hr]
    exact ((meshFitLaw_continuous M).tendsto _).comp hz
  simp only [one_mul]
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun _ => aemeasurable_id) aemeasurable_id).mpr ?_
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl

end ParticleReview.Shrinking.TimeClosure
