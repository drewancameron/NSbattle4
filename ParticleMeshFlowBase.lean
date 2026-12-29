module

public import ParticleMeshFlow
import RefreshGaussianRows
import RefreshInnovation

/-! # Adaptedness and boundedness of the historical count transform -/

@[expose] public section
noncomputable section
open MeasureTheory Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

theorem meshHistory_adapted (a b : ℝ) (n k : ℕ) :
    Measurable[completedFiltration M.toSamplerData n k]
      (fun ω => (meshHistoryCount M a b n ω k : ℝ)) := by
  let S := RefreshSchedule.gaussian M
  let f := meshCell M a b n
  have hf : Measurable f := meshCell_measurable M a b n
  have hb : ∃ B, ∀ x, |f x| ≤ B := ⟨1,fun x => by unfold f meshCell; split <;> simp⟩
  have hm : Measurable[completedFiltration M.toSamplerData n k]
      (fun ω : Noise M.toSamplerData n => ω.1) :=
    (comap_measurable (completedHistory M.toSamplerData n k)).fst
  have he (i : ℕ) (hi : i ∈ Finset.range k) :
      Measurable[completedFiltration M.toSamplerData n k]
        (fun ω => f (S.birth n ω (i+1))) := by
    have h := ((S.measurable_birthInnovation_completed n i f hf hb).add
      ((S.borelBirthLaw n i f hf hb).1.mono
        (deletionSigma_le_completed_succ M.toSamplerData n i) le_rfl)).mono
        ((completedFiltration M.toSamplerData n).mono (Finset.mem_range.mp hi)) le_rfl
    simpa only [RefreshSchedule.birthInnovation,Pi.add_def,sub_add_cancel] using h
  simp_rw [meshHistoryCount_cast,RefreshSchedule.recordMean,RefreshSchedule.liveMean]
  exact measurable_const.mul (((Finset.measurable_fun_sum _ fun j _ =>
    hf.comp ((measurable_pi_apply j).comp hm)).div_const _).add
    ((Finset.measurable_fun_sum _ he).div_const _))

theorem meshIntervalFlow_adapted (x : Point d) (l a : ℝ) (J : ℕ) (t : ℝ) (n k : ℕ) :
    Measurable[completedFiltration M.toSamplerData n k] (meshIntervalFlow M x l a J t n k) :=
  Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp
    (measurable_const.add ((meshHistory_adapted M l a n k).mul_const _)).neg)

theorem meshIntervalFlow_bound (x : Point d) (l a : ℝ) (J : ℕ) (t : ℝ)
    (hl : ∀ s, 0 ≤ meshLog M x J t s) (hi : ∀ s ≤ (J:ℝ), 0 ≤ meshImm M x (a-l) J t s)
    (n k : ℕ) (ω : Noise M.toSamplerData n) :
    ‖meshIntervalFlow M x l a J t n k ω‖ ≤ 1 := by
  rw [meshIntervalFlow,Complex.norm_of_nonneg (exp_nonneg _),exp_le_one_iff,neg_nonpos]
  exact add_nonneg (hi _ (min_le_right ..)) (mul_nonneg (Nat.cast_nonneg _) (hl _))

end ParticleReview.Shrinking
