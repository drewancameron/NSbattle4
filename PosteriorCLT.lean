module

public import PosteriorPaths
public import JointStoppedEvidence

/-! # Joint Gaussian limits for weighted posterior expectations

The fixed horizon retains evidence and all posterior expectations. At the first
strict hit the vector also retains the stopping time. All components are taken
from the same polygon and the same physical row law.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BoundedContinuousFunction

namespace NestedSampling
variable {d p : ℕ} {H : ℝ}

private theorem posterior_inverse_consistent (M : Model d)
    (K : (n : ℕ) → Noise M.toSamplerData n → ℕ)
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |total M.toSamplerData n ω (K n ω) - M.evidence|}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(total M.toSamplerData n ω (K n ω))⁻¹ - M.evidence⁻¹|}) atTop (𝓝 0) := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hg : ContinuousAt (fun x : ℝ => x⁻¹) M.evidence := continuousAt_id.inv₀ hz.ne'
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hg ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc δ hδ) (fun _ => bot_le)
  intro n
  apply measure_mono
  intro ω hω
  simp only [mem_ofPred_eq, ← Real.dist_eq] at hω ⊢
  exact le_of_not_gt fun h => (hd h).not_ge hω

set_option maxHeartbeats 1500000 in
/-- Replace the joint polygon projection by the completed sums and apply the
exact ratio identity with the same row's reciprocal. -/
private theorem posterior_delta (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (hH : 0 ≤ H) (u : ClockInterval H)
    {ν : ProbabilityMeasure (PosteriorPath p H)}
    (K : (n : ℕ) → Noise M.toSamplerData n → ℕ) (hK : ∀ n, Measurable (K n))
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |total M.toSamplerData n ω (K n ω) - M.evidence|}) atTop (𝓝 0))
    (S : (n : ℕ) → Noise M.toSamplerData n → ClockInterval H)
    (hS : ∀ n, Measurable (S n))
    (hmatch : Tendsto (fun n => runLaw M.toSamplerData n
      {ω | K n ω ≠ completed n (S n ω)}) atTop (𝓝 0))
    (T : (n : ℕ) → Noise M.toSamplerData n → ℝ) (hT : ∀ n, Measurable (T n))
    (D : PosteriorPath p H → ℝ)
    (hp : TendstoInDistribution (fun n ω => (T n ω, posteriorMarkLimit hH (S n ω)
      (observationPolygon M (posteriorTests M f) H n ω))) atTop
      (fun w => (D w, posteriorMarkLimit hH u w)) (runLaw M.toSamplerData) ν.toMeasure) :
    TendstoInDistribution (fun n ω => (T n ω, posteriorErrors M f n ω (K n ω))) atTop
      (fun w => (D w, posteriorLimit M f hH u w)) (runLaw M.toSamplerData) ν.toMeasure := by
  have hm (n) := (hT n).prodMk (measurable_posteriorMarkErrors M f n _ (hK n))
  have ha := tendstoInDistribution_of_row_perturbation hp hm
    (fun n => (hT n).prodMk ((continuous_posteriorMarkLimit hH).measurable.comp
      ((measurable_observationPolygon M (posteriorTests M f) hH n).prodMk (hS n)))) (by
      intro ε hε
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmatch
        (Eventually.of_forall fun _ => bot_le)
      filter_upwards [posteriorMarkErrors_uniform M f hH hε] with n hn
      apply measure_mono
      intro ω hω he
      simp only [mem_ofPred_eq, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self,
        norm_zero, max_eq_right (norm_nonneg _), he] at hω
      exact (hn ω (S n ω)).not_ge hω)
  have hmZ (n : ℕ) : Measurable (fun ω => (total M.toSamplerData n ω (K n ω))⁻¹) :=
    ((measurable_from_prod_countable_left (f := fun q : Noise M.toSamplerData n × ℕ =>
      total M.toSamplerData n q.1 q.2) (measurable_total M.toSamplerData n)).comp
      (measurable_id.prodMk (hK n))).inv
  have hb := prodMk_real_slutsky_rows ha hm hmZ (posterior_inverse_consistent M K hc)
  let g := fun q : (ℝ × (Fin (p+1) → ℝ)) × ℝ => (q.1.1, posteriorJacobian M f q.2 q.1.2)
  have hg : Continuous g := (continuous_fst.comp continuous_fst).prodMk
    ((continuous_posteriorJacobian M f).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  apply (hb.continuous_comp hg).congr
  · intro n
    exact ae_of_all _ fun ω => Prod.ext rfl (posteriorErrors_eq_jacobian M f n ω _).symm
  · exact EventuallyEq.rfl

set_option maxHeartbeats 1500000 in
/-- Joint fixed-horizon CLT, including time zero and linearly dependent marks. -/
theorem completedPosterior_clt (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (hH : 0 ≤ H) :
    ∃ ν : ProbabilityMeasure (PosteriorPath p H),
      GaussianPathLaw M (posteriorTests M f) H ν ∧
      PathMoments M (posteriorTests M f) H (fluctuation M (posteriorTests M f)) ν ∧
      CenteredLinearGaussian ν.toMeasure (posteriorLimit M f hH ⟨H,hH,le_rfl⟩) ∧
      TendstoInDistribution (fun n ω => posteriorErrors M f n ω (completed n H)) atTop
        (posteriorLimit M f hH ⟨H,hH,le_rfl⟩) (runLaw M.toSamplerData) ν.toMeasure := by
  obtain ⟨_,_,_,_,⟨ν,hg,_,hp,hm,_⟩,_⟩ := generalJointCLT M (posteriorTests M f) H hH
  refine ⟨ν,hg,hm,centeredLinearGaussian_of_paths hg hm _,?_⟩
  let u : ClockInterval H := ⟨H,hH,le_rfl⟩
  have hw := observationPolygon_clt_of_uniformWeak M (posteriorTests M f) hp
  have hl := posterior_delta M f hH u (ν := ν) (fun n _ => completed n H)
    (fun _ => measurable_const)
    (fun _ => completedEvidence_randomIndex_lln M hH _ (fun _ _ => le_rfl))
    (fun _ _ => u) (fun _ => measurable_const) (by simp [u])
    (fun _ _ => 0) (fun _ => measurable_const) (fun _ => 0)
    (hw.continuous_comp (g := fun w => ((0:ℝ),posteriorMarkLimit hH u w))
      (continuous_const.prodMk (posteriorMarkLimit hH u).continuous))
  exact hl.continuous_comp continuous_snd

/-- The first row of the joint linear map is the signed gap divided by the
positive slope magnitude, as in the bivariate first-hit law. -/
def posteriorTimeLimit (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (δ : ℝ) (u : ClockInterval H) : PosteriorPath p H →L[ℝ] ℝ where
  toFun w := ((1+δ)*r u*w u (.live (posteriorTests M f).likelihoodIndex) -
      δ*w u .evidence) / stoppingSlope M δ u
  map_add' _ _ := by simp only [ContinuousMap.add_apply, Pi.add_apply]; ring
  map_smul' _ _ := by simp only [ContinuousMap.smul_apply, Pi.smul_apply,
    RingHom.id_apply, smul_eq_mul]; ring
  cont := by fun_prop

def reportedPosteriorLimit (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (δ : ℝ) (hH : 0 ≤ H) (u : ClockInterval H) :
    PosteriorPath p H →L[ℝ] ℝ × ℝ × (Fin p → ℝ) :=
  (posteriorTimeLimit M f δ u).prod (posteriorLimit M f hH u)

/-- Neither the first hit nor the sum is capped in this statistic. -/
def reportedPosteriorErrors (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (δ t : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ × ℝ × (Fin p → ℝ) :=
  (Real.sqrt (population n) * (firstHitTime M δ n ω - t),
    posteriorErrors M f n ω (stopIndex M.toSamplerData n ω δ))

set_option maxHeartbeats 2000000 in
/-- The stopping time, evidence and all signed posterior ratios converge
jointly. The proof horizon can be any number strictly beyond the crossing. -/
theorem reportedPosterior_clt (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t)
    (htH : t < H) :
    let u : ClockInterval H := ⟨t,ht.le,htH.le⟩
    let A := reportedPosteriorLimit M f δ (ht.trans htH).le u
    ∃ ν : ProbabilityMeasure (PosteriorPath p H),
      GaussianPathLaw M (posteriorTests M f) H ν ∧
      PathMoments M (posteriorTests M f) H (fluctuation M (posteriorTests M f)) ν ∧
      CenteredLinearGaussian ν.toMeasure A ∧
      TendstoInDistribution (reportedPosteriorErrors M f δ t) atTop
        A (runLaw M.toSamplerData) ν.toMeasure := by
  intro u A
  let F := posteriorTests M f
  have hH := (ht.trans htH).le
  obtain ⟨_,_,_,_,⟨ν,hg,_,hp,hm,_⟩,_⟩ := generalJointCLT M F H hH
  refine ⟨ν,hg,hm,centeredLinearGaussian_of_paths hg hm A,?_⟩
  let K := fun n (ω : Noise M.toSamplerData n) => stopIndex M.toSamplerData n ω δ
  let S := fun n (ω : Noise M.toSamplerData n) => projIcc 0 H hH (firstHitTime M δ n ω)
  have hS (n) : Measurable (S n) := continuous_projIcc.measurable.comp (measurable_firstHitTime M δ n)
  have hs (n) (ω : Noise M.toSamplerData n) (hu : firstHitTime M δ n ω ≤ H) :
      S n ω = ⟨firstHitTime M δ n ω,div_nonneg (Nat.cast_nonneg _)
        (by unfold population; positivity),hu⟩ := projIcc_of_mem _ _
  let B := fun q : PosteriorPath p H × ClockInterval H => posteriorMarkLimit hH q.2 q.1
  let Y := fun n (ω : Noise M.toSamplerData n) => B (observationPolygon M F H n ω,S n ω)
  have hmY (n) : Measurable (Y n) := (continuous_posteriorMarkLimit hH).measurable.comp
    ((measurable_observationPolygon M F hH n).prodMk (hS n))
  have hpY := firstHitTime_joint_observable M F hδ ht htH heq (stoppingSlope_pos M hδ ht)
    (hasDerivAt_stoppingGapCentre M δ ht) (scaled_stoppingGap_stopIndex_vanishes M hδ) hp B
    (continuous_posteriorMarkLimit hH) Y hmY (fun n ω hu => by dsimp only [Y]; rw [hs n ω hu])
  have hmatch : Tendsto (fun n => runLaw M.toSamplerData n
      {ω | K n ω ≠ completed n (S n ω)}) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (stopIndexLLN M hδ ht heq (sub_pos.mpr htH)) (fun _ => bot_le)
    intro n
    apply measure_mono
    intro ω hω
    by_contra hbad
    have hsmall : |firstHitTime M δ n ω - t| < H-t := lt_of_not_ge hbad
    have hu : firstHitTime M δ n ω ≤ H := by
      linarith [(le_abs_self (firstHitTime M δ n ω - t)).trans_lt hsmall]
    apply hω
    rw [hs n ω hu]
    exact (completed_grid n (K n ω)).symm
  have hc (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |total M.toSamplerData n ω (K n ω) - M.evidence|}) atTop (𝓝 0) := by
    simpa only [K,stoppedTotal,stopIndex,stopTime,dite_eq_left (stopExists_of_pos M _ _ hδ),
      Option.getD_some] using stoppedEvidenceLLN M hδ hε
  exact posterior_delta M f hH u (ν := ν) K (fun n => measurable_stopIndex _ n δ) hc S hS hmatch
    (fun n ω => Real.sqrt (population n) * (firstHitTime M δ n ω - t))
    (fun n => ((measurable_firstHitTime M δ n).sub_const t).const_mul _)
    (posteriorTimeLimit M f δ u) hpY

end NestedSampling
