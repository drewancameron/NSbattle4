module

public import ParticleLateSmallNoiseCov
import all ParticleLateNoiseMax

/-! # Uniform small-cut estimates for the Gaussian innovations

The squared martingale norm costs at most a constant times the cut
mass plus inverse population. The terminal event is unrestricted, and
Doob's bound puts the maximum over the whole run inside the row norm.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {a C : ℝ} {f : Point d → ℝ}

private theorem small_noise_sq (ha : a ∈ Icc (0:ℝ) 1) (hC : 0 ≤ C)
    (hc : ∀ q x, replacementTest M q (rankMark M a) x ≤ rankMark M a x + C * a)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    (hs : ∀ x, a ≤ M.mass x → f x = 0) (n j k : ℕ) :
    (∫ ω, lateNoise (.gaussian M) f n j k ω ^ 2 ∂runLaw M.toSamplerData n) ≤
      (2*C+7) * ((a + 1 / population n) * remainingWeight n j) := by
  let S := RefreshSchedule.gaussian M
  let μ := runLaw M.toSamplerData n
  let g := fun (i : ℕ) x => r (((i+1:ℕ):ℝ) / population n) * f x
  have hg (i) : Measurable (g i) := hf.const_mul _
  have bg (i) : ∃ D, ∀ x, |g i x| ≤ D := by
    refine ⟨r (((i+1:ℕ):ℝ) / population n),fun x => ?_⟩
    unfold g
    rw [abs_mul,abs_of_pos (show 0 < r _ from Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (bf x)
  have hi (i) : Integrable (S.birthPredictableCov n i (g i) (g i)) μ :=
    integrable_condExp.congr (S.condExp_birthInnovation_mul n i _ _ (hg i) (hg i) (bg i) (bg i))
  have hN : 0 < population n := by unfold population; positivity
  have ha0 := ha.1
  simp only [lateNoise,div_pow,Real.sq_sqrt hN.le]
  rw [integral_div,div_le_iff₀ hN]
  conv_lhs => enter [2,ω]; rw [sq]
  rw [S.integral_birthInnovation_sum_mul n _ g g hg hg bg bg,
    integral_finsetSum _ (fun i _ => hi i)]
  apply (Finset.sum_le_sum (s := Finset.Ico j k)
    (fun i _ => small_birth_cov ha hC hc hf bf hs n i)).trans
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (eventWeight_Ico_le n j k)
    (by positivity)).trans_eq (by ring)

/-- The starting weight survives the maximal inequality, even when
the terminal event is chosen after seeing the entire row. -/
theorem gaussian_small_noise_discounted (M : Model d) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (n j : ℕ) {a : ℝ}, a ∈ Icc (0:ℝ) 1 →
      (∫ ω, gridTotal (.gaussian M) (rankMark M a) n ω j ∂runLaw M.toSamplerData n) ≤
        D * (a + 1 / population n) ∧
      ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
        (∀ x, a ≤ M.mass x → f x = 0) →
        L2Cap (runLaw M.toSamplerData n) (lateNoiseSup (.gaussian M) f n j)
          (D * Real.sqrt ((a + 1 / population n) * remainingWeight n j)) := by
  obtain ⟨C,hC,hc⟩ := gaussian_rank_kernel M
  let D := 2*C+7
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD.le,?_⟩
  intro n j a ha
  have ha0 := ha.1
  have hN : 0 < population n := by unfold population; positivity
  constructor
  · apply (rank_grid_mean_le ha hC (hc a ha) n j).trans
    unfold D
    field_simp
    nlinarith only [hC,mul_nonneg ha0 hN.le,mul_nonneg hC (mul_nonneg ha0 hN.le)]
  intro f hf bf hs
  let S := RefreshSchedule.gaussian M
  have hv : 0 < remainingWeight n j := Real.exp_pos _
  have h := lateNoise_martingale S hf bf n j
  obtain ⟨hm,hu⟩ := maximal_sq h (fun ω => by simp [lateNoise]) (abs_lateNoise_le S bf n j)
    (small_noise_sq ha hC (hc a ha) hf bf hs n j)
  have hmeas : Measurable (lateNoiseSup S f n j) :=
    Measurable.iSup fun k => continuous_abs.measurable.comp
      ((h.stronglyAdapted k).measurable.mono ((completedFiltration M.toSamplerData n).le _) le_rfl)
  refine ⟨lateNoiseSup S f n j,hm,(sq_le_sq₀ lpNorm_nonneg (by positivity)).mp ?_,fun _ => le_rfl⟩
  rw [lpNorm_two_sq_eq_integral_sq _ hmeas,mul_pow,Real.sq_sqrt (by positivity)]
  apply hu.trans
  change 4 * (D * _) ≤ _
  rw [← mul_assoc,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by unfold D; linarith : 4 ≤ D) hD.le) (by positivity)

/-- A single constant works at every event and for every deterministic
unit-bounded Borel test supported in the indicated strict rank cut. -/
theorem gaussian_small_noise (M : Model d) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (n j : ℕ) {a : ℝ}, a ∈ Icc (0:ℝ) 1 →
      (∫ ω, gridTotal (.gaussian M) (rankMark M a) n ω j ∂runLaw M.toSamplerData n) ≤
        D * (a + 1 / population n) ∧
      ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
        (∀ x, a ≤ M.mass x → f x = 0) →
        L2Cap (runLaw M.toSamplerData n) (lateNoiseSup (.gaussian M) f n j)
          (D * Real.sqrt (a + 1 / population n)) := by
  obtain ⟨D,hD,h⟩ := gaussian_small_noise_discounted M
  refine ⟨D,hD,fun n j a ha => ⟨(h n j ha).1,?_⟩⟩
  intro f hf bf hs
  apply ((h n j ha).2 hf bf hs).weaken
  have hv : remainingWeight n j ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
  have ha0 := ha.1
  have hN : 0 < population n := by unfold population; positivity
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_of_le_one_right (by positivity) hv)) hD

end ParticleReview.Shrinking
