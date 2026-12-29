module

public import ParticleRedrawLayer
public import EvidenceCentre
import AngularTrace
import FluidUniqueness

/-! # The true evidence as an integral of strict superlevel masses

Every level strictly between zero and one occurs on a shell with
positive rank below one. This gives an exact rank comparison at every
point, including equality on the shell. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set Metric
namespace ParticleReview
variable {d : ℕ} (M : Model d) {u : ℝ}

def redrawMass (u : ℝ) := M.prior.real {x | u < M.likelihood x}

private theorem redraw_shell (hu : u ∈ Ioo (0:ℝ) 1) :
    ∃ z : Point d, M.likelihood z = u ∧ redrawMass M u = M.mass z := by
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr M.dim
  obtain ⟨m,hm⟩ := M.minimum_zero
  obtain ⟨w,hw⟩ := exists_norm_eq (Point d) (zero_le_one : (0:ℝ) ≤ 1)
  let W : sphere (0 : Point d) 1 := ⟨w,mem_sphere_zero_iff_norm.mpr hw⟩
  let v := 2 * (-Real.log u)^M.b⁻¹
  have hl : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le)
  have hv : 0 ≤ v := mul_nonneg (by norm_num) (Real.rpow_nonneg hl _)
  let z := M.shellPoint m v W
  have hz : M.likelihood z = u := by
    simp [Model.likelihood,z,M.potential_shellPoint hm hv,v,
      Real.rpow_inv_rpow hl M.b_pos.ne',Real.exp_log hu.1]
  refine ⟨z,hz,?_⟩
  rw [redrawMass,← hz]
  simp_rw [M.likelihood_lt_iff_mass_lt]
  exact prior_mass_cut M ⟨ENNReal.toReal_nonneg,(M.mass_lt_one _).le⟩

theorem redrawMass_mem (hu : u ∈ Ioo (0:ℝ) 1) : redrawMass M u ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨z,hz,he⟩ := redraw_shell M hu
  obtain ⟨m,hm⟩ := M.minimum_zero
  have h1 : M.likelihood m = 1 := by simp [Model.likelihood,hm,Real.zero_rpow M.b_pos.ne']
  rw [he]
  exact ⟨lt_of_le_of_lt ENNReal.toReal_nonneg
    ((M.likelihood_lt_iff_mass_lt z m).mp (hz.trans_lt (hu.2.trans_eq h1.symm))),
    M.mass_lt_one _⟩

theorem redrawMass_iff (hu : u ∈ Ioo (0:ℝ) 1) (x : Point d) :
    u < M.likelihood x ↔ M.mass x < redrawMass M u := by
  obtain ⟨z,hz,he⟩ := redraw_shell M hu
  rw [he,← hz,M.likelihood_lt_iff_mass_lt]

private theorem prior_layer (u : ℝ) :
    (∫ x, geometricTail (fun _ => M.likelihood x) u ∂M.prior) = redrawMass M u := by
  let A := {x | u < M.likelihood x}
  have hm : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  have hA : MeasurableSet A := measurableSet_lt measurable_const hm
  change _ = M.prior.real A
  rw [← integral_indicator_one hA]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  by_cases hx : u < M.likelihood x
  · rw [indicator_of_mem (show x ∈ A from hx),Pi.one_apply,
      geometricTail_eq (J := 0) (fun j => iff_of_true hx (Nat.zero_le j)),pow_zero]
  · rw [indicator_of_notMem (show x ∉ A from hx),geometricTail_zero (fun _ => hx)]

theorem integrable_redrawMass : IntegrableOn (redrawMass M) (Ioo 0 1) := by
  have h := integrable_geometricTail_mean M.prior (fun x _ => M.likelihood x)
    (fun _ => M.toSamplerData.likelihood_measurable)
  simpa only [prior_layer] using h

theorem redrawMass_integral : (∫ u in Ioo (0:ℝ) 1, redrawMass M u) = M.evidence := by
  have he (x) : geometricEvidence (fun _ => M.likelihood x) = M.likelihood x := by
    have h := geometricTail_eq (l := fun _ => (1:ℝ)) (u := 0) (J := 0)
      (fun j => iff_of_true zero_lt_one (Nat.zero_le j))
    simp only [geometricTail,geometricEvidence,ite_eq_left zero_lt_one,mul_one,pow_zero] at h
    rw [geometricEvidence,tsum_mul_right,h,one_mul]
  have h := geometricEvidence_integral (μ := M.prior) (fun x _ => M.likelihood x)
    (fun _ => M.toSamplerData.likelihood_measurable)
    (fun x _ => ⟨(M.likelihood_pos x).le,M.likelihood_le_one x⟩)
  simpa only [he,prior_layer,Model.evidence] using h.symm

end ParticleReview
