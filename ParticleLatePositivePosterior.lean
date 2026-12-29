module

public import ParticleLatePositive
public import ParticleLatePosteriorMark

/-! # Positive limiting variance for a posterior contrast

Centering makes the prior integral of the influence zero. Since the
likelihood is strictly positive, a constant influence would force the
original observable to be constant almost everywhere.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling NestedSampling.EvidenceBounds
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {f : Point d → ℝ} {V : ℝ}

theorem posteriorInfluence_nonconstant (hf : BB f)
    (hn : ¬ ∃ a : ℝ, f =ᵐ[M.prior] fun _ => a) :
    ¬ ∃ a : ℝ, posteriorInfluence M f =ᵐ[M.prior] fun _ => a := by
  rintro ⟨a,ha⟩
  have h0 := posteriorInfluence_integral M hf.meas hf.bound.choose_spec
  rw [integral_congr_ae ha,integral_const,probReal_univ,one_smul] at h0
  have hZ : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  refine hn ⟨posteriorMean M f,?_⟩
  filter_upwards [ha] with x hx
  have he : M.likelihood x * (f x - posteriorMean M f) / M.evidence = 0 := hx.trans h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    ((div_eq_zero_iff.mp he).resolve_right hZ.ne')).resolve_left (M.likelihood_pos x).ne')

theorem latePosteriorVariance_pos (hf : BB f)
    (hn : ¬ ∃ a : ℝ, f =ᵐ[M.prior] fun _ => a)
    (hv : Tendsto (fun l : ℕ => scheduledTotalVariance (.gaussian M) l
      (posteriorInfluence M f)) atTop (𝓝 V)) : 0 < V :=
  lateMarkedVariance_pos (.gaussian M) (RefreshSchedule.gaussian_reversible M)
    (posteriorInfluence_bb M hf.meas hf.bound.choose_spec)
    (posteriorInfluence_nonconstant M hf hn) hv

end ParticleReview.Shrinking
