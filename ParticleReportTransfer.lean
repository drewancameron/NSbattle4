module

public import ParticleJointLaw
public import ParticleAdaptiveReportScale
public import JointRecordSourceFiniteCLT
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Transferring a finite physical report law on the original rows

A coordinatewise L² comparison transfers the finite-dimensional law.
All orders of the new statistics are controlled separately to transfer
mixed moments, scaled biases and actual covariances.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling
namespace ParticleReview
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

/-- A finite list may replace some or all of the physical observables, keeping
their fluid centres and two-slot driving covariance. -/
theorem jointCLT_of_rowL2 (hrev : S.Reversible) (hH : 0 ≤ H) (Q : Fin p → Report d H)
    (V : (n : ℕ) → Noise M.toSamplerData n → Fin p → ℝ)
    (hm : ∀ n i, Measurable (fun ω =>
      Real.sqrt (population n) * (V n ω i - target M (Q i))))
    (hc : ∀ i, RowL2 M (fun n ω =>
      Real.sqrt (population n) * (V n ω i - target M (Q i)) - reportValue S (Q i) n ω))
    (hb : ∀ i (k : ℕ), 0 < k → ∃ D : ℝ, ∀ n,
      let X := fun ω => Real.sqrt (population n) * (V n ω i - target M (Q i))
      MemLp X k (runLaw M.toSamplerData n) ∧ lpNorm X k (runLaw M.toSamplerData n) ≤ D) :
    let X := fun n ω i => Real.sqrt (population n) * (V n ω i - target M (Q i))
    let G := multivariateGaussian 0 (reportCov S Q)
    (reportCov S Q).PosSemidef ∧
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (X n ω)) atTop id (runLaw M.toSamplerData) G ∧
    ReportMoments M X (fun z i => z i) G ∧
    ReportScale M V (fun i => target M (Q i)) (reportCov S Q) := by
  intro X G
  obtain ⟨hp,hd,_⟩ := jointCLT S hrev hH Q
  have hv := vector_clt_of_row_L2
    (x := fun n ω i => reportValue S (Q i) n ω) (y := X)
    hd (fun n i => measurable_reportValue S (Q i) n) hm hc
  have hf : Continuous (fun z : EuclideanSpace ℝ (Fin p) => fun i => z i) :=
    continuous_pi (fun i => PiLp.continuous_apply 2 _ i)
  have hi : TendstoInDistribution X atTop (fun z i => z i) (runLaw M.toSamplerData) G :=
    hv.continuous_comp hf
  have hmo := reportMoments_of_clt hi hm hb
  have hz (i : Fin p) : (∫ z, z i ∂G) = 0 := by
    let L := EuclideanSpace.proj (𝕜 := ℝ) i
    change (∫ z, L z ∂G) = 0
    rw [L.integral_comp_id_comm IsGaussian.integrable_id]
    simp only [G,integral_id_multivariateGaussian,map_zero]
  have hl (i : Fin p) : MemLp (fun z => z i) 2 G :=
    IsGaussian.memLp_dual G (EuclideanSpace.proj i) 2 (by norm_num)
  refine ⟨hp,hv,hmo,reportScale_of_moments V _ _ _ hmo hz (fun i j => ?_)⟩
  have hcov := (covariance_eq_sub (hl i) (hl j)).symm.trans
    (covariance_eval_multivariateGaussian hp i j)
  simpa only [hz,zero_mul,sub_zero,Pi.mul_apply] using hcov

end ParticleReview
