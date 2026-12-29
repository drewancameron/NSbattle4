module

public import ParticleRawMomentTransfer
public import ParticleRawObservationMoments

/-! # Full joint moments for both adaptive interpolations -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology
namespace ParticleReview
variable {d m l : ℕ} {H : ℝ} {M : Model d} {κ : ℝ} (S : AdaptiveRule M)

/-- The seven moment fields of the challenge for both versions of the full
physical observation. All limiting moments are evaluated on the same Gaussian
path law that appears in the two convergence hypotheses. -/
theorem raw_fullObservation_pathMoments (F : Tests M m l) (hH : 0 ≤ H) (hb : S.FloorMoments H)
    (ν : ProbabilityMeasure (LimitPaths H (Coord m l))) (hg : RawGaussianLaw M κ F H ν)
    (X : (n : ℕ) → Noise M.toSamplerData n → LimitPaths H (Coord m l))
    (hX : TendstoInDistribution X atTop id (runLaw M.toSamplerData) ν.toMeasure)
    (hmX : ∀ n, Measurable (X n)) (E : (n : ℕ) → Noise M.toSamplerData n → ℝ)
    (hmE : ∀ n, Measurable (E n)) (hiE : ∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n))
    (htE : Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0))
    (hclose : ∀ n ω (t : ClockInterval H), ‖S.scaled F n ω t - X n ω t‖ ≤ E n ω)
    (hpoly : TendstoInDistribution (fun n ω => polygonPath (by omega : 0 < n+2) H (S.scaled F n ω))
      atTop id (runLaw M.toSamplerData) ν.toMeasure) :
    RawJointPathMoments M κ F H (S.scaled F) ν ∧
      RawJointPathMoments M κ F H (fun n ω => polygon H (n+2) (S.scaled F n ω)) ν := by
  have hf (n) (t : ClockInterval H) : Measurable (fun ω => S.scaled F n ω t) :=
    (S.finiteJumpExpansion_scaled F hH n).measurable_value t
  have hrow := S.scaled_sup_integral F hH hb
  let P := fun n ω => polygonPath (by omega : 0 < n+2) H (S.scaled F n ω)
  have hp n : Measurable (P n) := measurable_polygonPath (by omega) _ (fun t ht j =>
    (measurable_pi_apply _).comp (hf n ⟨t,ht⟩))
  refine ⟨raw_pathMoments_of_uniform_approximation M F hH ν hg _ hf
    (fun n ω => (S.finiteJumpExpansion_scaled F hH n).bounded ω)
    (S.measurable_scaled_pathSup F hH) (fun j => ⟨_,fun n => ((hrow j).choose_spec n).1⟩)
    X hX hmX E hmE hiE htE hclose, ?_⟩
  have hnm (n) : Measurable (fun ω => pathSup H (polygon H (n+2) (S.scaled F n ω))) := by
    have he (ω) : pathSup H (polygon H (n+2) (S.scaled F n ω)) = ‖P n ω‖ :=
      (ContinuousMap.norm_eq_iSup_norm (P n ω)).symm
    rw [funext he]
    exact (hp n).norm
  refine raw_pathMoments_of_uniform_approximation M F hH ν hg
    (fun n ω => polygon H (n+2) (S.scaled F n ω))
    (fun n t => ContinuousMap.measurable_iff_eval.mp (hp n) t)
    (fun n ω => ⟨‖P n ω‖,forall_mem_range.mpr ((P n ω).norm_coe_le_norm)⟩)
    hnm (fun j => ⟨_,fun n => ((hrow j).choose_spec n).2⟩)
    P hpoly hp (fun _ _ => 0) (fun _ => measurable_const) (fun _ => memLp_const (0:ℝ)) ?_ ?_
  · simp
  · intro n ω t
    change ‖P n ω t - P n ω t‖ ≤ 0
    simp

end ParticleReview
