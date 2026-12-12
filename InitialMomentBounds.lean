module

public import InitialObservationCLT
public import Mathlib.Probability.Moments.SubGaussian

/-! # Uniform moments of the initial empirical fluctuations -/

@[expose] public section
noncomputable section
open scoped NNReal
open MeasureTheory ProbabilityTheory Set
namespace NestedSampling
variable {d : ℕ}

/-- A bounded initial test satisfies the same Hoeffding MGF bound at the
fluctuation scale in every row, including under the full run law. -/
theorem initial_liveMean_subGaussian (D : SamplerData d) {f : Point d → ℝ}
    (hf : Measurable f) {a b : ℝ} (hb : ∀ x, f x ∈ Icc a b) (n : ℕ) :
    HasSubgaussianMGF (fun ω => Real.sqrt (population n) *
      (liveMean D n ω 0 f - ∫ x, f x ∂D.prior)) ((‖b - a‖₊ / 2) ^ 2) (runLaw D n) := by
  let c := (‖b - a‖₊ / 2) ^ 2
  let g (x : Point d) := f x - ∫ y, f y ∂D.prior
  let μ := Measure.pi (fun _ : Label n => D.prior)
  have hg : HasSubgaussianMGF g c D.prior :=
    hasSubgaussianMGF_of_mem_Icc hf.aemeasurable (ae_of_all _ hb)
  have hm : Measurable g := hf.sub_const _
  have hsum : HasSubgaussianMGF (fun v : Label n → Point d => ∑ i, g (v i))
      (∑ _i : Label n, c) μ := by
    apply HasSubgaussianMGF.sum_of_iIndepFun (X := fun (i : Label n) (v : Label n → Point d) => g (v i))
      (s := Finset.univ) (c := fun _ => c)
    · exact iIndepFun_pi (fun _ => hm.aemeasurable)
    · intro i _
      have hp := measurePreserving_eval (fun _ : Label n => D.prior) i
      exact HasSubgaussianMGF.of_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hg)
  have hN : 0 < population n := by unfold population; positivity
  have hs := Real.sqrt_pos.mpr hN
  have hn : (Fintype.card (Label n) : ℝ) = population n := by simp [Label, population]
  have hscale := hsum.const_mul (Real.sqrt (population n))⁻¹
  have hc : (NNReal.mk (((Real.sqrt (population n))⁻¹) ^ 2) (sq_nonneg _)) * (∑ _i : Label n, c) = c := by
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_mk, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, NNReal.coe_natCast, hn, inv_pow, Real.sq_sqrt hN.le]
    field_simp
  have hscaled : HasSubgaussianMGF (fun v : Label n → Point d => (Real.sqrt (population n))⁻¹ * ∑ i, g (v i)) c μ :=
    hc ▸ hscale
  have hrow : MeasurePreserving (fun ω : Noise D n => ω.1) (runLaw D n) μ :=
    measurePreserving_fst
  apply (HasSubgaussianMGF.of_map hrow.measurable.aemeasurable (hrow.map_eq.symm ▸ hscaled)).congr
  apply ae_of_all
  intro ω
  change (Real.sqrt (population n))⁻¹ * (∑ i, (f (ω.1 i) - _)) =
    Real.sqrt (population n) * ((∑ i, f (ω.1 i)) / population n - _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
  apply (mul_right_inj' hs.ne').mp
  simp only [← mul_assoc, mul_inv_cancel₀ hs.ne', Real.mul_self_sqrt hN.le, one_mul]
  rw [mul_sub, mul_div_cancel₀ _ hN.ne']

private theorem moment_bound_of_subGaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) (j : ℕ) :
    Integrable (fun ω => |X ω| ^ j) μ ∧
    (∫ ω, |X ω| ^ j ∂μ) ≤ j.factorial * (2 * Real.exp (c / 2 : ℝ)) := by
  have hp : Integrable (fun ω => Real.exp (X ω)) μ := by simpa using h.integrable_exp_mul 1
  have hm : Integrable (fun ω => Real.exp (-X ω)) μ := by simpa using h.integrable_exp_mul (-1)
  have hi := (hp.add hm).const_mul (j.factorial : ℝ)
  have hb (ω) : |X ω| ^ j ≤ (j.factorial : ℝ) * (Real.exp (X ω) + Real.exp (-X ω)) := by
    have hj := (div_le_iff₀ (show (0 : ℝ) < j.factorial by positivity)).mp
      (Real.pow_div_factorial_le_exp _ (abs_nonneg (X ω)) j)
    rw [mul_comm] at hj
    apply hj.trans
    gcongr
    rcases le_total 0 (X ω) with hω | hω
    · rw [abs_of_nonneg hω]; linarith [Real.exp_pos (-X ω)]
    · rw [abs_of_nonpos hω]; linarith [Real.exp_pos (X ω)]
  have hI : Integrable (fun ω => |X ω| ^ j) μ := hi.mono'
    ((continuous_abs.measurable.comp_aemeasurable h.aemeasurable).pow_const _).aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa using hb ω)
  refine ⟨hI, (integral_mono hI hi hb).trans ?_⟩
  simp only [Pi.add_apply, integral_const_mul, integral_add hp hm]
  have h1 := h.mgf_le 1
  have h2 := h.mgf_le (-1)
  simp [mgf] at h1 h2
  gcongr
  linarith

/-- Absolute moments of centred, scaled bounded initial test averages are
uniformly bounded in the population size. -/
theorem initial_liveMean_moment_bound (D : SamplerData d) {f : Point d → ℝ}
    (hf : Measurable f) {a b : ℝ} (hb : ∀ x, f x ∈ Icc a b) (j : ℕ) :
    ∃ B : ℝ, ∀ n, let X := fun ω => Real.sqrt (population n) *
        (liveMean D n ω 0 f - ∫ x, f x ∂D.prior)
      Integrable (fun ω => |X ω| ^ j) (runLaw D n) ∧
        (∫ ω, |X ω| ^ j ∂runLaw D n) ≤ B :=
  ⟨_, fun n => moment_bound_of_subGaussian (initial_liveMean_subGaussian D hf hb n) j⟩

end NestedSampling
