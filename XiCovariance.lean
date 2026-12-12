module

public import BackwardSeries
public import FluidTrim
import Mathlib.Probability.Moments.Variance

/-! # Integrability and positivity of the backward covariance kernel -/

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal ProbabilityTheory
namespace NestedSampling
variable {d : ℕ}

private def liveLaw (M : Model d) (s : ℝ) : Measure (Point d) :=
  ENNReal.ofReal (r s)⁻¹ • M.prior.restrict {x | M.mass x < r s}

private theorem integral_liveLaw (M : Model d) (s : ℝ) (f : Point d → ℝ) :
    ∫ x, f x ∂liveLaw M s = fluidLiveMean M s f := by
  rw [liveLaw, integral_smul_measure, fluidLiveMean_eq_setIntegral,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (show 0 ≤ r s from (Real.exp_pos _).le)), smul_eq_mul, div_eq_inv_mul]

private theorem liveLaw_probability (M : Model d) {s : ℝ} (hs : 0 ≤ s) :
    IsProbabilityMeasure (liveLaw M s) := by
  have h := (integral_liveLaw M s (fun _ => 1)).trans (fluidLiveMean_one M hs)
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at h
  have hfin : liveLaw M s univ ≠ ⊤ := fun ht => by simp [ht] at h
  exact ⟨by simpa [ENNReal.ofReal_toReal hfin] using congrArg ENNReal.ofReal h⟩

private theorem measurable_fluidMean_param {A : Type*} [MeasurableSpace A] (M : Model d)
    {s : A → ℝ} (hs : Measurable s) {F : A → Point d → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun y => fluidLiveMean M (s y) (F y)) := by
  have hr : Measurable (fun y => r (s y)) := Real.measurable_exp.comp hs.neg
  have hcut : Measurable (fun p : A × Point d => cutTest M (r (s p.1)) (F p.1) p.2) :=
    Measurable.ite (measurableSet_lt (M.measurable_mass.comp measurable_snd)
      (hr.comp measurable_fst)) hF measurable_const
  exact hcut.stronglyMeasurable.integral_prod_right'.measurable.div hr

private theorem abs_liveCov_le (M : Model d) {s : ℝ} (hs : 0 ≤ s)
    {f g : Point d → ℝ} {B C : ℝ} (hf : ∀ x, |f x| ≤ B) (hg : ∀ x, |g x| ≤ C) :
    |testCov (fluidLiveMean M s) f g| ≤ 2 * (B * C) := by
  let := liveLaw_probability M hs
  have bound {u : Point d → ℝ} {b : ℝ} (hu : ∀ x, |u x| ≤ b) : |fluidLiveMean M s u| ≤ b := by
    rw [← integral_liveLaw]
    simpa using norm_integral_le_of_norm_le_const (f := u) (μ := liveLaw M s) (C := b) (ae_of_all _ hu)
  have hfg : ∀ x, |f x * g x| ≤ B * C := fun x => by
    rw [abs_mul]
    exact mul_le_mul (hf x) (hg x) (abs_nonneg (g x)) ((abs_nonneg (f x)).trans (hf x))
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have hh := mul_le_mul (bound hf) (bound hg) (abs_nonneg _) ((abs_nonneg _).trans (hf 0))
  linarith [bound hfg]

theorem backwardBirthCov_integrableOn (M : Model d) {m : Point d} (hm : M.V m = 0)
    (hτ : ∀ (a : Ioo (0 : ℝ) 1) (g : Point d → ℝ), Measurable g →
      (∃ B : ℝ, ∀ x, |g x| ≤ B) → tau M a g = M.massAngularTrace m a g)
    {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) {f g : Point d → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) (bg : ∃ B : ℝ, ∀ x, |g x| ≤ B) :
    IntegrableOn (fun s => testCov (fluidLiveMean M s) (backward M s t f) (backward M s v g))
      (Ioo 0 (min t v)) := by
  obtain ⟨B, hB⟩ := (backwardRegular_of_tau_eq_massAngularTrace M hm hτ t f hf bf 0 t
    le_rfl ht le_rfl).2.1
  obtain ⟨C, hC⟩ := (backwardRegular_of_tau_eq_massAngularTrace M hm hτ v g hg bg 0 v
    le_rfl hv le_rfl).2.1
  let s (y : ℝ) := max 0 y
  have hs : Measurable s := measurable_const.max measurable_id
  have hs0 y : 0 ≤ s y := le_max_left _ _
  have hF := measurable_backward_of_tau_eq_massAngularTrace M hm hτ
    (hs.comp measurable_fst) measurable_const (fun p : ℝ × Point d => hs0 p.1)
    measurable_snd hf bf.choose_spec (t := fun _ => t)
  have hG := measurable_backward_of_tau_eq_massAngularTrace M hm hτ
    (hs.comp measurable_fst) measurable_const (fun p : ℝ × Point d => hs0 p.1)
    measurable_snd hg bg.choose_spec (t := fun _ => v)
  let F y := backward M (s y) t f
  let G y := backward M (s y) v g
  have hmeas : Measurable (fun y => testCov (fluidLiveMean M (s y)) (F y) (G y)) :=
    (measurable_fluidMean_param M hs (F := fun y x => F y x * G y x) (hF.mul hG)).sub
      ((measurable_fluidMean_param M hs (F := F) hF).mul (measurable_fluidMean_param M hs (F := G) hG))
  apply IntegrableOn.congr_fun (f := fun y => testCov (fluidLiveMean M (s y)) (F y) (G y)) _ _
    measurableSet_Ioo
  · apply IntegrableOn.of_bound (by simp [Real.volume_Ioo]) hmeas.aestronglyMeasurable (2 * (B*C))
    apply (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ _)
    intro y hy
    have he : s y = y := max_eq_right hy.1.le
    simpa [F, G, he] using abs_liveCov_le M hy.1.le
      (hB y ⟨hy.1.le, (lt_min_iff.mp hy.2).1.le⟩) (hC y ⟨hy.1.le, (lt_min_iff.mp hy.2).2.le⟩)
  · intro y hy
    simp [F, G, s, max_eq_right hy.1.le]

theorem testCov_sum_nonneg (μ : Measure (Point d)) [IsProbabilityMeasure μ]
    {k : ℕ} (u : Fin k → Point d → ℝ) (a : Fin k → ℝ) (h : ∀ i, MemLp (u i) 2 μ) :
    0 ≤ ∑ i, ∑ j, a i * a j * testCov (fun f => ∫ x, f x ∂μ) (u i) (u j) := by
  let U i := fun x => a i * u i x
  have hU (i) : MemLp (U i) 2 μ := (h i).const_mul (a i)
  have hp := variance_nonneg (∑ i, U i) μ
  rw [variance_sum hU] at hp
  convert hp using 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show covariance (U i) (U j) μ = a i * (a j * covariance (u i) (u j) μ) by
    simp only [U, covariance_const_mul_left, covariance_const_mul_right]; ring,
    covariance_eq_sub (h i) (h j)]
  simp [testCov, mul_assoc]

theorem xiCov_positive_semidefinite (M : Model d) {m : Point d} (hm : M.V m = 0)
    (hτ : ∀ (a : Ioo (0 : ℝ) 1) (g : Point d → ℝ), Measurable g →
      (∃ B : ℝ, ∀ x, |g x| ≤ B) → tau M a g = M.massAngularTrace m a g)
    {H : ℝ} (k : ℕ) (t : Fin k → Icc (0 : ℝ) H) (f : Fin k → Point d → ℝ)
    (a : Fin k → ℝ) (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C) :
    0 ≤ ∑ i, ∑ j, a i * a j * xiCov M (t i) (f i) (t j) (f j) := by
  classical
  let U s i := backward M s (t i) (f i)
  have hL (s : ℝ) (hs : 0 ≤ s) (i : Fin k) (μ : Measure (Point d)) [IsFiniteMeasure μ] :
      MemLp (U s i) 2 μ := by
    by_cases hst : s ≤ t i
    · have hreg := backwardRegular_of_tau_eq_massAngularTrace M hm hτ H (f i) (hf i) (bf i)
          s (t i) hs hst (t i).2.2
      obtain ⟨B,hB⟩ := hreg.2.1
      exact MemLp.of_bound hreg.1.aestronglyMeasurable B (ae_of_all _ (hB s ⟨le_rfl,hst⟩))
    · change MemLp (backward M s (t i) (f i)) 2 μ
      rw [backward_eq_of_le M (le_of_not_ge hst)]
      exact MemLp.of_bound (hf i).aestronglyMeasurable _ (ae_of_all _ (bf i).choose_spec)
  let P i j := testCov (fun h => ∫ x, h x ∂M.prior) (U 0 i) (U 0 j)
  let B i j s := testCov (fluidLiveMean M s) (U s i) (U s j)
  let J (i j : Fin k) := Ioo 0 (min (t i : ℝ) (t j))
  let K i j := (J i j).indicator (B i j)
  have hK (i j) : Integrable (K i j) := (backwardBirthCov_integrableOn M hm hτ
    (t i).2.1 (t j).2.1 (hf i) (hf j) (bf i) (bf j)).integrable_indicator measurableSet_Ioo
  have he (i j) : xiCov M (t i) (f i) (t j) (f j) = P i j + ∫ s, K i j s := by
    dsimp only [K]
    rw [integral_indicator measurableSet_Ioo]
    rfl
  have hprior := testCov_sum_nonneg M.prior (U 0) a (fun i => hL 0 le_rfl i M.prior)
  have htime (s : ℝ) : 0 ≤ ∑ i, ∑ j, a i * a j * K i j s := by
    by_cases hs : 0 < s
    · let := liveLaw_probability M hs.le
      let b (i : Fin k) := if s < t i then a i else 0
      have h := testCov_sum_nonneg (liveLaw M s) (U s) b (fun i => hL s hs.le i _)
      convert h using 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hi : s < t i <;> by_cases hj : s < t j <;>
        simp [K, J, B, b, mem_Ioo, hs, lt_min_iff, hi, hj, testCov, integral_liveLaw]
    · simp [K, J, mem_Ioo, hs]
  have hbirth : 0 ≤ ∫ s, ∑ i, ∑ j, a i * a j * K i j s := integral_nonneg htime
  have hsum : (∫ s, ∑ i, ∑ j, a i * a j * K i j s) =
      ∑ i, ∑ j, a i * a j * ∫ s, K i j s := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (hK i j).const_mul _)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => (hK i j).const_mul _)]
    simp only [integral_const_mul]
  rw [hsum] at hbirth
  simpa only [he, mul_add, Finset.sum_add_distrib, P] using add_nonneg hprior hbirth

end NestedSampling
