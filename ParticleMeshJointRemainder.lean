module

public import ParticleMeshJointTotal
public import ParticleLateStopRemainder
public import ParticleLateVarianceLimit
import all InitialBirthCLT

/-! # From fixed prefixes to the corrected evidence at the strict hit

Only the terminal test on a fixed prefix needs to approximate the desired
bounded observable. No coupling of the rows or independence hypothesis is
used. The tolerance may shrink at any rate.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking

private theorem mesh_test_transfer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B Y : Ω → ℂ}
    (ha : Integrable A μ) (hb : Integrable B μ)
    (hy : Measurable Y) (by' : ∀ ω, ‖Y ω‖ ≤ 1) (a b : ℂ) :
    ‖(∫ ω, (A ω - a) * Y ω ∂μ) - (∫ ω, (B ω - b) * Y ω ∂μ)‖ ≤
      (∫ ω, ‖A ω - B ω‖ ∂μ) + ‖a - b‖ := by
  have hi : Integrable (fun ω => (A ω - a) * Y ω) μ :=
    (ha.sub (integrable_const _)).mul_bdd hy.aestronglyMeasurable (ae_of_all _ by')
  have hj : Integrable (fun ω => (B ω - b) * Y ω) μ :=
    (hb.sub (integrable_const _)).mul_bdd hy.aestronglyMeasurable (ae_of_all _ by')
  rw [← integral_sub hi hj]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hn : Integrable (fun ω => ‖A ω - B ω‖) μ := (ha.sub hb).norm
  rw [← show (∫ _ : Ω, ‖a-b‖ ∂μ) = ‖a-b‖ by simp,
    ← integral_add hn (integrable_const _)]
  apply integral_mono (hi.sub hj).norm (hn.add (integrable_const _))
  intro ω
  change ‖(A ω - a) * Y ω - (B ω - b) * Y ω‖ ≤ ‖A ω - B ω‖ + ‖a-b‖
  rw [← sub_mul, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (by' ω)).trans ?_
  rw [show A ω - a - (B ω - b) = A ω - B ω - (a-b) by ring]
  exact norm_sub_le ..

variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ}

/-- The two successive limits used in the late transfer. -/
def MeshApprox (T : ∀ j : ℕ, MeshTest M.toSamplerData j)
    (A : ∀ n, Noise M.toSamplerData n → ℂ) (a : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n in atTop,
    (∫ ω, ‖A n ω - (T j).value n (completed n j) ω‖ ∂runLaw M.toSamplerData n) +
      ‖a - (T j).centre n‖ ≤ ε

/-- The strict hit can be dependent on the test and the evidence. -/
theorem mesh_remainder_centred (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (T : ∀ j : ℕ, MeshTest M.toSamplerData j) {A : ∀ n, Noise M.toSamplerData n → ℂ}
    (ha : ∀ n, Integrable (A n) (runLaw M.toSamplerData n)) {a : ℂ}
    (hclose : MeshApprox M T A a) (u : ℝ) :
    Tendsto (fun n => ∫ ω, (A n ω - a) * Complex.exp ((u * (Real.sqrt (population n) *
      (normalizedRemainder M δ n ω - M.evidence)) : ℝ) * Complex.I) ∂runLaw M.toSamplerData n)
      atTop (𝓝 0) := by
  let D := M.toSamplerData
  let S := RefreshSchedule.gaussian M
  let G := M.likelihood
  let X n ω := Real.sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence)
  let Z (j : ℕ) n ω := Real.sqrt (population n) * (totalAt S j G n ω - M.evidence)
  let B (j : ℕ) n := (T j).value n (completed n j)
  let b (j n : ℕ) := (T j).centre n
  let Y n ω := Complex.exp ((u * X n ω : ℝ) * Complex.I)
  have hg : Measurable G := D.likelihood_measurable
  have hG : ∀ x, |G x| ≤ 1 := (PositivePayoff.likelihood M).bounded
  have hX n : Measurable (X n) := ((measurable_normalizedRemainder M δ n).sub_const _).const_mul _
  have hZ j n : Measurable (Z j n) := ((measurable_totalAt S j hg n).sub_const _).const_mul _
  have hB j n : Measurable (B j n) :=
    ((T j).adapted n _).mono ((completedFiltration D n).le _) le_rfl
  have hz (j : ℕ) : Tendsto (fun n => ∫ ω, (B j n ω - b j n) *
      Complex.exp ((u * Z j n ω : ℝ) * Complex.I) ∂runLaw D n) atTop (𝓝 0) :=
    (T j).total S (RefreshSchedule.gaussian_reversible M) (Nat.cast_nonneg _) hg hG u
  have hr := normalizedRemainder_approx M hδ hd
  refine late_limit hz tendsto_const_nhds ?_
  intro ε hε
  have hp : 0 < 2 * |u| + 1 := by positivity
  filter_upwards [hclose _ (half_pos hε), hr.2.2 _ (div_pos (half_pos hε) hp)] with j hj hj'
  filter_upwards [hj, hj'] with n hn hn'
  rw [dist_eq_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (∫ ω, (B j n ω - b j n) * Y n ω ∂runLaw D n) _).trans ?_
  have hi : Integrable (B j n) (runLaw D n) :=
    .of_bound (hB j n).aestronglyMeasurable 1 (ae_of_all _ ((T j).bound n _))
  have hy : Measurable (Y n) := by unfold Y; fun_prop
  have ht := mesh_test_transfer (ha n) hi hy (fun _ => (Complex.norm_exp_ofReal_mul_I _).le) a (b j n)
  refine (add_le_add (ht.trans hn) ?_).trans (add_halves ε).le
  have hm : MemLp (X n - Z j n) 2 (runLaw D n) := by
    have hz' : MemLp (totalAt S j G n) 2 (runLaw D n) :=
      .of_bound (measurable_totalAt S j hg n).aestronglyMeasurable 1
        (ae_of_all _ fun ω => abs_gridTotal S hG n ω _)
    exact (((hr.2.1 n).sub (memLp_const _)).const_mul _).sub
      ((hz'.sub (memLp_const _)).const_mul _)
  refine (mesh_phase_transfer (hX n) (hZ j n) hm ((hB j n).sub_const (b j n))
    ((T j).diff_le n _) u).trans ?_
  have he : X n - Z j n = fun ω => Real.sqrt (population n) *
      (normalizedRemainder M δ n ω - totalAt S j G n ω) := by
    ext1 ω
    simp only [Pi.sub_apply,X,Z]; ring
  rw [he]
  exact (mul_le_mul (le_add_of_nonneg_right zero_le_one) hn' lpNorm_nonneg hp.le).trans
    (mul_div_cancel₀ (ε/2) hp.ne').le

/-- Factorized joint transform at every positive shrinking tolerance, including
the population mesh. The observable approximation concerns only ranks when
the chosen A is a rank test. -/
theorem mesh_remainder_joint (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (T : ∀ j : ℕ, MeshTest M.toSamplerData j) {A : ∀ n, Noise M.toSamplerData n → ℂ}
    (ha : ∀ n, Integrable (A n) (runLaw M.toSamplerData n)) {a : ℂ}
    (hclose : MeshApprox M T A a) (u : ℝ) :
    Tendsto (fun n => ∫ ω, A n ω * Complex.exp ((u * (Real.sqrt (population n) *
      (normalizedRemainder M δ n ω - M.evidence)) : ℝ) * Complex.I) ∂runLaw M.toSamplerData n)
      atTop (𝓝 (a * (Real.exp (-(u^2/2) * lateVariance M) : ℂ))) := by
  let D := M.toSamplerData
  let X n ω := Real.sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence)
  let Y n ω := Complex.exp ((u * X n ω : ℝ) * Complex.I)
  have hX n : Measurable (X n) := ((measurable_normalizedRemainder M δ n).sub_const _).const_mul _
  have h := (shrinking_remainder_all M hδ hd).1.tendsto_charFun u
  have hy : Tendsto (fun n => ∫ ω, Y n ω ∂runLaw D n) atTop
      (𝓝 (Real.exp (-(u^2/2) * lateVariance M) : ℂ)) := by
    rw [Measure.map_id, charFun_centered _ (lateVariance_pos M).le u] at h
    exact h.congr fun n => charFun_row (hX n).aemeasurable u
  have ht := (mesh_remainder_centred M hδ hd T ha hclose u).add (hy.const_mul a)
  rw [zero_add] at ht
  refine ht.congr fun n => ?_
  have hm : Measurable (Y n) := by unfold Y; fun_prop
  have hb ω : ‖Y n ω‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I _).le
  have hi : Integrable (Y n) (runLaw D n) := .of_bound hm.aestronglyMeasurable 1 (ae_of_all _ hb)
  have hj : Integrable (fun ω => A n ω * Y n ω) (runLaw D n) :=
    (ha n).mul_bdd hm.aestronglyMeasurable (ae_of_all _ hb)
  change (∫ ω, (A n ω - a) * Y n ω ∂runLaw D n) + a * (∫ ω, Y n ω ∂runLaw D n) = _
  simp_rw [sub_mul]
  rw [integral_sub hj (hi.const_mul _), integral_const_mul, sub_add_cancel]

end ParticleReview.Shrinking
