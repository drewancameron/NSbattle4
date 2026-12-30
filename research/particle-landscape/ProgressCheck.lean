-- Recheck the progress review using only the public import.
import ParticleExtensions

noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory
namespace ProgressCheck

variable {d : ℕ} (M : Model d) {κ δ α B U : ℝ} {f u : Point d → ℝ}

/-- The general posterior moment argument applies to both original adaptive
Gaussian rows at a strict crossing, including payoffs with a zero region. -/
theorem bounded_ratio (hκ : 0 < κ) (hδ : 0 < δ)
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (bf : ∀ x, |f x| ≤ B)
    (ha : 0 < α) (ha1 : α ≤ 1)
    (hs : ∀ᵐ x ∂M.prior, 0 < f x ↔ M.mass x < α)
    (hu : Measurable u) (bu : ∀ x, |u x| ≤ U) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
      Mix.Report (runLaw M.toSamplerData)
        (fun n ω => A.zeroPosterior f u n ω (A.zeroIndex f δ n ω))
        ((∫ x, f x * u x ∂M.prior) / (∫ x, f x ∂M.prior)) V := by
  have hz := zeroGap_mean_pos M hf h0 bf ha ha1 hs
  obtain ⟨t,ht,eqn,left,right⟩ := zeroGap_crossing M hf h0 bf ha ha1 hs hδ
  obtain ⟨V,hV,both⟩ := adaptiveZeroPosteriorCLT M hκ ht.le hf bf hz hu bu
  refine ⟨V,hV,fun A hA => ?_⟩
  have hm := A.measurable_zeroIndex hf δ
  have hw := both A hA (A.zeroIndex f δ) hm
    (A.zeroIndex_lln hκ hA hf h0 bf hδ ht eqn left right)
  exact ⟨A.measurable_zeroPosterior_index hf hu _ hm, hw,
    A.menuPosterior_bias_variance (fun _ hH => raw_recordCut_moments_both M hκ hH hA)
      hf h0 bf hδ ht eqn left right hu bu hz hV hw⟩

/-- Specialize to the physical likelihood and the original uncapped hit. -/
theorem physical_ratio (hκ : 0 < κ) (hδ : 0 < δ)
    (hu : Measurable u) (bu : ∀ x, |u x| ≤ U) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
      Mix.Report (runLaw M.toSamplerData)
        (fun n ω => A.zeroPosterior M.likelihood u n ω (A.hitIndex n ω δ))
        ((∫ x, M.likelihood x * u x ∂M.prior) / (∫ x, M.likelihood x ∂M.prior)) V := by
  have bf (x : Point d) : |M.likelihood x| ≤ 1 := by
    rw [abs_of_pos (M.likelihood_pos x)]
    exact M.likelihood_le_one x
  have hs : ∀ᵐ x ∂M.prior, 0 < M.likelihood x ↔ M.mass x < 1 :=
    ae_of_all _ fun x => iff_of_true (M.likelihood_pos x) (M.mass_lt_one x)
  obtain ⟨V,hV,both⟩ := bounded_ratio M hκ hδ (EvidenceBounds.likelihood M).meas
    (fun x => (M.likelihood_pos x).le) bf one_pos le_rfl hs hu bu
  refine ⟨V,hV,fun A hA => ?_⟩
  simpa only [A.zeroIndex_likelihood] using both A hA

#print axioms bounded_ratio
#print axioms physical_ratio
end ProgressCheck
