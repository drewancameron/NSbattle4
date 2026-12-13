module

public import StoppingCrossing
public import StoppedPathDelta
public import BackwardNoiseVector

/-! # Joint Gaussian law of the first strict hit and its completed evidence -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology Matrix

namespace NestedSampling
variable {d m l : ℕ}

/-- The Jacobian takes (live likelihood, completed evidence) to (hit time, report). -/
def stoppedEvidenceJacobian (M : Model d) (δ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1+δ)*r t/stoppingSlope M δ t, -δ/stoppingSlope M δ t; 0, 1]

def liveEvidenceCovMatrix (M : Model d) (F : Tests M m l) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let j : Fin 2 → Coord m l := ![.live F.likelihoodIndex, .evidence]
  fun i k => limitCov M F t (j i) t (j k)

/-- Full covariance of the uncapped bivariate Gaussian, in the order (time, evidence). -/
def jointStoppedEvidenceCov (M : Model d) (F : Tests M m l) (δ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let A := stoppedEvidenceJacobian M δ t
  A * liveEvidenceCovMatrix M F t * A.transpose

private theorem jointStoppedEvidenceCov_entry (M : Model d) (F : Tests M m l) (δ t : ℝ)
    (i j : Fin 2) : jointStoppedEvidenceCov M F δ t i j =
      ∑ v, (∑ u, stoppedEvidenceJacobian M δ t i u * liveEvidenceCovMatrix M F t u v) *
        stoppedEvidenceJacobian M δ t j v := by
  unfold jointStoppedEvidenceCov
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]

/-- The off-diagonal keeps both the live/evidence covariance and the evidence variance. -/
theorem jointStoppedEvidenceCov_cross (M : Model d) (F : Tests M m l) (δ t : ℝ) :
    jointStoppedEvidenceCov M F δ t 0 1 =
      ((1+δ)*r t*limitCov M F t (.live F.likelihoodIndex) t .evidence -
        δ*limitCov M F t .evidence t .evidence) / stoppingSlope M δ t := by
  simp [jointStoppedEvidenceCov_entry, stoppedEvidenceJacobian, liveEvidenceCovMatrix,
    Fin.sum_univ_two]
  ring

theorem jointStoppedEvidenceCov_report (M : Model d) (F : Tests M m l) (δ t : ℝ) :
    jointStoppedEvidenceCov M F δ t 1 1 = limitCov M F t .evidence t .evidence := by
  simp [jointStoppedEvidenceCov_entry,stoppedEvidenceJacobian,liveEvidenceCovMatrix,Fin.sum_univ_two]

theorem jointStoppedEvidenceCov_time (M : Model d) (F : Tests M m l) (δ t : ℝ) :
    let a := (1+δ)*r t / stoppingSlope M δ t
    let b := -δ / stoppingSlope M δ t
    let S :=  liveEvidenceCovMatrix M F t
    jointStoppedEvidenceCov M F δ t 0 0 = a^2*S 0 0 + a*b*(S 0 1 + S 1 0) + b^2*S 1 1 := by
  simp [jointStoppedEvidenceCov_entry,stoppedEvidenceJacobian,Fin.sum_univ_two]
  ring

private theorem liveEvidenceCovMatrix_psd (M : Model d) (F : Tests M m l)
    {H : ℝ} (u : ClockInterval H) {ν : ProbabilityMeasure (LimitPaths H (Coord m l))}
    (hg : GaussianPathLaw M F H ν) : (liveEvidenceCovMatrix M F u).PosSemidef := by
  let j : Fin 2 → Coord m l := ![.live F.likelihoodIndex, .evidence]
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i k
    change limitCov M F u (j k) u (j i) = limitCov M F u (j i) u (j k)
    simp only [← hg.1 u u, covEntry, mul_comm]
  · intro a
    have h := (hg.2 2 (fun _ => u) j a).1
    simpa only [star_trivial, dotProduct, mulVec, Finset.mul_sum, liveEvidenceCovMatrix,
      j,mul_assoc,mul_left_comm,mul_comm] using h

theorem jointStoppedEvidenceCov_posSemidef (M : Model d) (F : Tests M m l) (δ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) : (jointStoppedEvidenceCov M F δ t).PosSemidef := by
  obtain ⟨_,_,_,_,⟨ν,hg,_⟩,_⟩ := generalJointCLT M F t ht
  exact (liveEvidenceCovMatrix_psd M F (⟨t,ht,le_rfl⟩ : ClockInterval t) hg).mul_mul_conjTranspose_same
    (stoppedEvidenceJacobian M δ t)

theorem scaled_stoppingGap_stopIndex_vanishes (M : Model d) {δ : ℝ} (hδ : 0 < δ)
    (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |Real.sqrt (population n) * stoppingGap M n ω δ (stopIndex M.toSamplerData n ω δ)|})
      atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  have hb := (tendsto_quadrature_error_bound.const_mul (2+δ))
  rw [mul_zero] at hb
  filter_upwards [hb.eventually_lt_const hε] with n hn
  have hnone : ∀ ω, ¬ ε ≤ |Real.sqrt (population n) * stoppingGap M n ω δ (stopIndex M.toSamplerData n ω δ)|
    := fun ω => ((scaled_stoppingGap_stopIndex_le M n ω hδ).trans_lt hn).not_ge
  simp only [hnone, Set.ofPred_false, measure_empty]

/-- The exact, uncapped pair on the physical run law. -/
def jointStoppedEvidence (M : Model d) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) : Fin 2 → ℝ :=
  ![Real.sqrt (population n) * (firstHitTime M δ n ω - t),
    Real.sqrt (population n) * (stoppedTotal M hδ n ω - M.evidence)]

/-- Joint CLT at the unique positive crossing. The bivariate normal has the full
transformed covariance, including its off-diagonal entry. -/
theorem jointStoppedEvidence_clt (M : Model d) (F : Tests M m l) {δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (jointStoppedEvidence M hδ t n ω))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (jointStoppedEvidenceCov M F δ t)) := by
  let H := t+1
  have htH : t < H := lt_add_one _
  obtain ⟨_,_,_,_,⟨ν,hg,_,hp,_⟩,_⟩ := generalJointCLT M F H (ht.trans htH).le
  let u : ClockInterval H := ⟨t,ht.le,htH.le⟩
  let B := fun p : LimitPaths H (Coord m l) × ClockInterval H => p.1 p.2 .evidence
  let Y := fun n (ω : Noise M.toSamplerData n) => Real.sqrt (population n) * (stoppedTotal M hδ n ω - M.evidence)
  have hmY (n : ℕ) : Measurable (Y n) := ((measurable_stoppedTotal M hδ n).sub_const _).const_mul _
  have hpair := firstHitTime_joint_observable M F hδ ht htH heq (stoppingSlope_pos M hδ ht)
    (hasDerivAt_stoppingGapCentre M δ ht) (scaled_stoppingGap_stopIndex_vanishes M hδ) hp B
    ((continuous_apply _).comp continuous_eval) Y hmY (by
      intro n ω hs
      change Y n ω = polygon H (n+2) (fluctuation M F n ω) ((stopIndex M.toSamplerData n ω δ : ℝ)/population n) .evidence
      rw [polygon_grid]
      simp [Y,fluctuation,observation,centre,completed_grid,stoppedTotal,stopIndex,stopTime,
        stopExists_of_pos M n ω hδ])
  apply gaussianVector_clt_of_projections (runLaw M.toSamplerData) (jointStoppedEvidence M hδ t) _
    (jointStoppedEvidenceCov M F δ t) (jointStoppedEvidenceCov_posSemidef M F δ ht.le)
  · intro a
    let L := fun p : ℝ × ℝ => a 0 * p.1 + a 1 * p.2
    have h := hpair.continuous_comp (g := L) (by dsimp [L]; fun_prop)
    let b : Fin 2 → ℝ := ![a 0*((1+δ)*r t/stoppingSlope M δ t), a 1-a 0*δ/stoppingSlope M δ t]
    let j : Fin 2 → Coord m l := ![.live F.likelihoodIndex, .evidence]
    have he := (hg.2 2 (fun _ => u) j b).2
    have h' : TendstoInDistribution (fun n ω => ∑ i, a i * jointStoppedEvidence M hδ t n ω i)
        atTop (fun w => ∑ i, b i * w u (j i)) (runLaw M.toSamplerData) ν.toMeasure := by
      apply h.congr
      · intro n
        apply ae_of_all
        intro ω
        simp [L, Fin.sum_univ_two,jointStoppedEvidence,Y]
      · apply ae_of_all
        intro w
        simp [L, Fin.sum_univ_two,b,j,B,u]
        ring
    have hq : (∑ i, ∑ k, b i * b k * limitCov M F u (j i) u (j k)) =
        ∑ i, ∑ k, a i * a k * jointStoppedEvidenceCov M F δ t i k := by
      simp [Fin.sum_univ_two,b,j,u,jointStoppedEvidenceCov_entry,liveEvidenceCovMatrix,
        stoppedEvidenceJacobian]
      ring
    refine ⟨h'.forall_aemeasurable,aemeasurable_id,?_⟩
    convert! h'.tendsto using 2
    congr 1
    exact Subtype.ext (by simp only [Measure.map_id,he,hq])
  · intro n i
    fin_cases i
    · exact (((measurable_firstHitTime M δ n).sub_const _).const_mul _).aemeasurable
    · exact (hmY n).aemeasurable

/-- Every positive tolerance has a unique crossing and the uncapped joint law at it. -/
theorem exists_jointStoppedEvidence_clt (M : Model d) (F : Tests M m l) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ remainderCentre M t = δ * deadCentre M t ∧
      (∀ s, 0 < s → remainderCentre M s = δ * deadCentre M s → s = t) ∧
      TendstoInDistribution (fun n ω => WithLp.toLp 2 (jointStoppedEvidence M hδ t n ω))
        atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (jointStoppedEvidenceCov M F δ t)) := by
  obtain ⟨t,ht,heq,hu⟩ := exists_unique_evidenceCrossing M hδ
  exact ⟨t,ht,heq,hu,jointStoppedEvidence_clt M F hδ ht heq⟩

end NestedSampling
