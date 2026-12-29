module

public import ParticleLateVarianceResponse
public import EvidenceInference
import ParticleG3Gaussian
import ParticleG3Response
import Mathlib.Probability.Moments.Variance

/-! # A uniform lower bound for the smooth evidence variance

The initial response has prior mean equal to the evidence at every
horizon. On a fixed band near prior mass one its value remains below
that mean by a fixed positive distance. The initial term alone therefore
keeps the total population variance separated from zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {H : ℝ}

private theorem likelihood_below_evidence : ∃ y, M.likelihood y < M.evidence := by
  by_contra! h
  have he : (fun _ => M.evidence) =ᵐ[M.prior] M.likelihood :=
    (integral_eq_iff_of_ae_le (integrable_const _) M.integrable_likelihood (ae_of_all _ h)).mp
      (by simp [Model.evidence])
  have hm : (∫ x, M.likelihood x * M.likelihood x ∂M.prior) = M.evidence * M.evidence := by
    apply (integral_congr_ae (he.symm.mul he.symm)).trans
    simp
  have hp := likelihood_priorVariance_pos M
  simp only [testCov,hm] at hp
  simp [Model.evidence] at hp

/-- A fixed outer band and a fixed positive gap work for all terminal times. -/
theorem evidenceResponse_initial_gap :
    ∃ t η : ℝ, 0 < t ∧ 0 < η ∧ ∀ H : ℝ, 0 ≤ H →
      ∀ x, r t ≤ M.mass x → evidenceResponse M 0 H x ≤ M.evidence - η := by
  obtain ⟨y,hy⟩ := likelihood_below_evidence M
  obtain ⟨C,hC,hb⟩ := evidenceForcing_decay M
  let η := (M.evidence - M.likelihood y) / 2
  have hη : 0 < η := half_pos (sub_pos.mpr hy)
  let t := min (1 - M.mass y) (η / (1 + C))
  have ht : 0 < t := lt_min (sub_pos.mpr (M.mass_lt_one y)) (by positivity)
  have hr : M.mass y ≤ r t := by
    have hu : t ≤ 1 - M.mass y := min_le_left ..
    exact le_trans (by linarith : M.mass y ≤ -t + 1) (Real.add_one_le_exp _)
  have htη : (1 + C) * t ≤ η := (le_div_iff₀' (by positivity)).mp (min_le_right ..)
  refine ⟨t,η,ht,hη,fun H hH x hx => ?_⟩
  have hl : M.likelihood x ≤ M.likelihood y :=
    le_of_not_gt fun h => (hr.trans hx).not_gt ((M.likelihood_lt_iff_mass_lt y x).mp h)
  have hu := (le_abs_self _).trans ((evidenceResponse_initial_bound M hC hb ht.le hH hx).trans htη)
  unfold η at hu ⊢
  linarith

theorem evidenceResponse_initial_mean (hH : 0 ≤ H) :
    (∫ x, evidenceResponse M 0 H x ∂M.prior) = M.evidence := by
  have he : totalCurve (.gaussian M) H M.likelihood 0 = evidenceResponse M 0 H :=
    totalCurve_gaussian M hH (EvidenceBounds.likelihood M)
  have h := fluidLiveMean_totalCurve (.gaussian M) (RefreshSchedule.gaussian_reversible M)
    le_rfl hH (EvidenceBounds.likelihood M).meas
      (fun x => (abs_of_pos (M.likelihood_pos x)).trans_le (M.likelihood_le_one x))
  rw [he] at h
  simpa [fluidLiveMean,r,cutTest,M.mass_lt_one,Model.evidence] using h

/-- Even the initial part of the completed evidence variance stays positive
uniformly over the whole half-line. -/
theorem evidenceResponse_initial_variance_lower :
    ∃ v : ℝ, 0 < v ∧ ∀ H : ℝ, 0 ≤ H →
      v ≤ testCov (fun f => ∫ x, f x ∂M.prior) (evidenceResponse M 0 H) (evidenceResponse M 0 H) := by
  obtain ⟨t,η,ht,hη,hgap⟩ := evidenceResponse_initial_gap M
  have hr : r t < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  refine ⟨η^2 * (1 - r t),mul_pos (by positivity) (sub_pos.mpr hr),fun H hH => ?_⟩
  let A := {x | M.mass x < r t}
  have hA : MeasurableSet A := measurableSet_lt M.measurable_mass measurable_const
  have ha : M.prior.real Aᶜ = 1 - r t := by
    rw [probReal_compl_eq_one_sub hA,prior_mass_cut M (a := r t) ⟨(Real.exp_pos _).le,hr.le⟩]
  let U := evidenceResponse M 0 H
  have h := boundedBorel_evidenceResponse M (A := Unit) (s := fun _ => 0)
    measurable_const (fun _ => le_rfl) (fun _ => hH)
  have h0 := h.comp (g := fun x : Point d => ((),x)) (measurable_const.prodMk measurable_id)
  have hu : MemLp U 2 M.prior :=
    MemLp.of_bound h0.meas.aestronglyMeasurable h0.bound.choose (ae_of_all _ h0.bound.choose_spec)
  have hp : testCov (fun f => ∫ x, f x ∂M.prior) U U =
      ∫ x, (U x - M.evidence)^2 ∂M.prior := by
    rw [show testCov (fun f => ∫ x, f x ∂M.prior) U U = variance U M.prior by
      simp only [testCov,variance_eq_sub hu,pow_two,Pi.mul_apply]]
    rw [variance_eq_integral hu.aemeasurable]
    unfold U
    rw [evidenceResponse_initial_mean M hH]
  have hi : Integrable (fun x => (U x - M.evidence)^2) M.prior :=
    (hu.sub (memLp_const M.evidence)).integrable_sq
  rw [← ha,hp]
  apply le_trans _ (setIntegral_le_integral (s := Aᶜ) hi (ae_of_all _ fun _ => sq_nonneg _))
  refine setIntegral_ge_of_const_le_real hA.compl (measure_ne_top _ _)
    (fun x hx => ?_) hi.integrableOn
  have hg : U x ≤ M.evidence - η := hgap H hH x (le_of_not_gt hx)
  rw [← neg_sq (U x - M.evidence)]
  exact pow_le_pow_left₀ hη.le (by linarith) 2

/-- A single positive lower bound works at every nonnegative horizon, including
arbitrarily late deterministic tolerance crossings. -/
theorem evidenceAsymptoticVariance_lower :
    ∃ v : ℝ, 0 < v ∧ ∀ H : ℝ, 0 ≤ H → v ≤ evidenceAsymptoticVariance M H := by
  obtain ⟨v,hv,h⟩ := evidenceResponse_initial_variance_lower M
  refine ⟨v,hv,fun H hH => le_add_of_le_of_nonneg (h H hH) ?_⟩
  rcases hH.eq_or_lt with he | hp
  · simp [← he]
  · exact (evidenceResponse_birthVariance_pos M hp).le

end ParticleReview.Shrinking
