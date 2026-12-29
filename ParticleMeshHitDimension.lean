module

public import ParticleMeshHitExpansion

/-! # Physical stopping-time expansion at and above the critical dimension

At equality the evidence fluctuation and empirical moment both remain.
Strictly above the critical dimension the evidence term vanishes. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {ρ c : ℝ}

theorem mesh_time_critical_of_peak (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hdim : (d:ℝ) = 4*M.b) (hc : MeshPeak M (peakExponent M) c) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |sqrt (population n) * (t n - firstHitTime M (δ n) n ω) -
        sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence) / M.evidence -
        c * (meshMoment M (1/2) n ω (meshIndex (ρ * M.evidence) n) -
          sqrt (ρ * M.evidence) / (1/2+1))|}) atTop (𝓝 0) := by
  have hD : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : peakExponent M = 1/2 := (div_eq_iff hD.ne').mpr (by linarith)
  simpa only [hp,sub_self,Real.rpow_zero,one_mul,← Real.sqrt_eq_rpow] using
    mesh_time_expansion_of_peak M hδ hr hρ ht (peakExponent_pos M) hp.le le_rfl hc ε hε

theorem mesh_time_supercritical_of_peak (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hdim : 4*M.b < (d:ℝ)) (hc : MeshPeak M (peakExponent M) c) (ε : ℝ) (hε : 0 < ε) :
    let p := peakExponent M
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |(population n)^p * (t n - firstHitTime M (δ n) n ω) -
        c * (meshMoment M p n ω (meshIndex (ρ * M.evidence) n) -
          (ρ * M.evidence)^p / (p+1))|}) atTop (𝓝 0) := by
  intro p
  have hD : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : p < 1/2 := (div_lt_iff₀ hD).mpr (by linarith)
  have h := mesh_time_expansion_of_peak M hδ hr hρ ht (peakExponent_pos M) hp.le le_rfl hc _
    (half_pos hε)
  have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at hh
  let E := fun n => {ω |
    ε ≤ |(population n)^p * (t n - firstHitTime M (δ n) n ω) -
      c * (meshMoment M p n ω (meshIndex (ρ * M.evidence) n) -
        (ρ * M.evidence)^p / (p+1))|}
  suffices h' : Tendsto (fun n => (runLaw M.toSamplerData n).real (E n)) atTop (𝓝 0) by
    have ht' := ENNReal.tendsto_ofReal h'
    rw [ENNReal.ofReal_zero] at ht'
    exact ht'.congr fun _ => ofReal_measureReal
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun _ => hb.trans_le measureReal_nonneg,?_⟩
  intro η hη
  obtain ⟨B,hB,hb⟩ := mesh_remainder_tight M hδ (le_refl (1/2:ℝ)) (half_pos hη)
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hl := (((tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp hN).mul_const B).div_const M.evidence
  rw [zero_mul,zero_div] at hl
  filter_upwards [hh.eventually_lt_const (half_pos hη),hl.eventually_lt_const (half_pos hε)]
    with n hn hs
  change (runLaw M.toSamplerData n).real _ < η/2 at hn
  refine (measureReal_mono ?_).trans_lt ((measureReal_union_le _ _).trans_lt
    ((add_lt_add_of_le_of_lt (hb n) hn).trans_eq (add_halves η)))
  intro ω hω
  apply or_iff_not_imp_left.mpr
  intro hbad
  rw [Set.mem_ofPred_eq,← Real.sqrt_eq_rpow] at hbad
  have hN' : 0 < population n := by unfold population; positivity
  have he : |(population n)^(p-1/2) * (sqrt (population n) *
      (normalizedRemainder M δ n ω - M.evidence)) / M.evidence| < ε/2 := by
    rw [abs_div,abs_of_pos hz,abs_mul,abs_of_pos (rpow_pos_of_pos hN' _),abs_mul,
      abs_of_nonneg (sqrt_nonneg _)]
    simp only [Function.comp_apply,neg_sub] at hs
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_of_not_gt fun h => hbad h.le)
        (rpow_pos_of_pos hN' _).le) hz.le).trans_lt hs
  by_contra hsmall
  rw [Set.mem_ofPred_eq] at hsmall
  unfold E at hω
  rw [Set.mem_ofPred_eq] at hω
  apply hω.not_gt
  apply abs_lt.mpr
  constructor <;> linarith only [abs_lt.mp he,abs_lt.mp (lt_of_not_ge hsmall)]

end ParticleReview.Shrinking
