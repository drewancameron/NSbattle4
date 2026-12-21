module

public import RefreshBackwardRegularity
public import EvidenceCovarianceRegular
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Bounded Borel covariance and positivity for ordered Markov products

The common birth time is integrated only up to the earlier terminal time.
At each positive time the quadratic form is a covariance under the strict
live law, with coefficients of expired tests set to zero. -/

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
namespace NestedSampling
variable {d : ℕ}

private def refreshLiveLaw (M : Model d) (s : ℝ) : Measure (Point d) :=
  ENNReal.ofReal (r s)⁻¹ • M.prior.restrict {x | M.mass x < r s}

private theorem integral_refreshLiveLaw (M : Model d) (s : ℝ) (f : Point d → ℝ) :
    ∫ x, f x ∂refreshLiveLaw M s = fluidLiveMean M s f := by
  rw [refreshLiveLaw, integral_smul_measure, fluidLiveMean_eq_setIntegral,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (show 0 ≤ r s from (Real.exp_pos _).le)), smul_eq_mul, div_eq_inv_mul]

private theorem refreshLiveLaw_probability (M : Model d) {s : ℝ} (hs : 0 ≤ s) :
    IsProbabilityMeasure (refreshLiveLaw M s) := by
  have h := (integral_refreshLiveLaw M s (fun _ => 1)).trans (fluidLiveMean_one M hs)
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at h
  have hfin : refreshLiveLaw M s univ ≠ ⊤ := fun ht => by simp [ht] at h
  exact ⟨by simpa [ENNReal.ofReal_toReal hfin] using congrArg ENNReal.ofReal h⟩

variable (M : Model d) (Rs : List (Kernel (Point d) (Point d)))
    (hRs : ∀ R ∈ Rs, IsMarkovKernel R)

theorem refreshBackward_eq_of_le {s t : ℝ} (hst : t ≤ s)
    (f : Point d → ℝ) : refreshBackward M Rs s t f = f := by
  funext x
  unfold refreshBackward
  rw [tsum_eq_single 0]
  · rfl
  · intro k hk
    cases k with
    | zero => contradiction
    | succ k => simp [refreshBackwardTerm, timeSimplex_eq_empty_of_le k hst]

include hRs
namespace EvidenceBounds
variable {A : Type*} [MeasurableSpace A]

/-- Joint measurability and a uniform bound for the backward response to a
bounded Borel family of terminal tests. -/
theorem refreshResponse {s t : A → ℝ} (hs : Measurable s) (ht : Measurable t)
    (hs0 : ∀ y, 0 ≤ s y) {H : ℝ} (htH : ∀ y, t y ≤ H)
    {f : A → Point d → ℝ} (hf : BB (Function.uncurry f)) :
    BB (fun p : A × Point d => refreshBackward M Rs (s p.1) (t p.1) (f p.1) p.2) := by
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨measurable_refreshBackward_param M Rs hRs (hs.comp measurable_fst)
    (ht.comp measurable_fst) (fun y => hs0 y.1) measurable_snd
    (f := fun p => f p.1) (hf.meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)), ?_⟩
  let g (k : ℕ) := C * ((2 * H) ^ k / k.factorial)
  have hg : Summable g := (Real.summable_pow_div_factorial _).mul_left C
  refine ⟨max C (∑' k, g k), ?_⟩
  rintro ⟨y,x⟩
  by_cases hst : s y ≤ t y
  · refine le_max_of_le_right (tsum_of_norm_bounded
      (f := fun k => refreshBackwardTerm M Rs (t y) (f y) k (s y) x) hg.hasSum (fun k => ?_))
    apply (abs_refreshBackwardTerm_le M Rs hRs (hs0 y) hst
      (f := f y) (fun z => hC (y,z)) k x).trans
    apply mul_le_mul_of_nonneg_left _ ((abs_nonneg _).trans (hC (y,x)))
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith)
      (by linarith [hs0 y, htH y]) _) (by positivity)
  · rw [refreshBackward_eq_of_le M Rs (le_of_not_ge hst)]
    exact le_max_of_le_left (hC (y,x))

/-- Joint bound for the covariance under the live law, with all three times
and both terminal tests allowed to vary together. -/
theorem refreshBirthKernel {s t v : A → ℝ} (hs : Measurable s) (ht : Measurable t) (hv : Measurable v)
    (hs0 : ∀ y, 0 ≤ s y) {H : ℝ} (hsH : ∀ y, s y ≤ H) (htH : ∀ y, t y ≤ H) (hvH : ∀ y, v y ≤ H)
    {f g : A → Point d → ℝ} (hf : BB (Function.uncurry f)) (hg : BB (Function.uncurry g)) :
    BB (fun y => testCov (fluidLiveMean M (s y))
      (refreshBackward M Rs (s y) (t y) (f y)) (refreshBackward M Rs (s y) (v y) (g y))) := by
  have hu := refreshResponse M Rs hRs hs ht hs0 htH hf
  have hw := refreshResponse M Rs hRs hs hv hs0 hvH hg
  exact ((hu.mul hw).fluid M hs hsH).sub ((hu.fluid M hs hsH).mul (hw.fluid M hs hsH))

/-- The bounded Borel covariance input for the evidence projections G5.58–60. -/
theorem refreshKernel {t v : A → ℝ} (ht : Measurable t) (hv : Measurable v)
    {H : ℝ} (htH : ∀ y, t y ≤ H) (hvH : ∀ y, v y ≤ H)
    {f g : A → Point d → ℝ} (hf : BB (Function.uncurry f)) (hg : BB (Function.uncurry g)) :
    BB (fun y => refreshXiCov M Rs (t y) (f y) (v y) (g y)) := by
  have hU := refreshResponse M Rs hRs (s := fun _ => 0) measurable_const ht (fun _ => le_rfl) htH hf
  have hV := refreshResponse M Rs hRs (s := fun _ => 0) measurable_const hv (fun _ => le_rfl) hvH hg
  unfold refreshXiCov
  refine BB.add (((hU.mul hV).integral M.prior).sub
    ((hU.integral M.prior).mul (hV.integral M.prior))) ?_
  let s (p : A × ℝ) := max 0 (min H p.2)
  have hs : Measurable s := measurable_const.max (measurable_const.min measurable_snd)
  have h0 p : 0 ≤ s p := le_max_left _ _
  have hb p : s p ≤ max 0 H := max_le_max le_rfl (min_le_left _ _)
  let K (p : A × ℝ) := testCov (fluidLiveMean M (s p))
    (refreshBackward M Rs (s p) (t p.1) (f p.1)) (refreshBackward M Rs (s p) (v p.1) (g p.1))
  have hK : BB K := refreshBirthKernel M Rs hRs hs (ht.comp measurable_fst)
    (hv.comp measurable_fst) h0 hb (fun p => (htH p.1).trans (le_max_right _ _))
    (fun p => (hvH p.1).trans (le_max_right _ _))
    (f := fun p => f p.1) (g := fun p => g p.1)
    (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  let S := {p : A × ℝ | p.2 ∈ Ioo 0 (min (t p.1) (v p.1))}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd ((ht.min hv).comp measurable_fst))
  have : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) H)) := by
    constructor
    simp [Real.volume_Ioo]
  convert (hK.mask hS).integral (volume.restrict (Ioo (0:ℝ) H)) using 1
  funext y
  change _ = ∫ z in Ioo 0 H, (Ioo 0 (min (t y) (v y))).indicator (fun z => K (y,z)) z
  have hsub : Ioo 0 (min (t y) (v y)) ⊆ Ioo 0 H :=
    Ioo_subset_Ioo le_rfl ((min_le_left _ _).trans (htH y))
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  have he : s (y,z) = z := by
    simp only [s, min_eq_right (hsub hz).2.le, max_eq_right hz.1.le]
  simp only [K,he]

end EvidenceBounds

theorem refreshBackwardBirthCov_integrableOn
    {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) {f g : Point d → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) (bg : ∃ B : ℝ, ∀ x, |g x| ≤ B) :
    IntegrableOn (fun s => testCov (fluidLiveMean M s)
      (refreshBackward M Rs s t f) (refreshBackward M Rs s v g)) (Ioo 0 (min t v)) := by
  let s (y : ℝ) := max 0 (min (min t v) y)
  have hs : Measurable s := measurable_const.max (measurable_const.min measurable_id)
  have h0 y : 0 ≤ s y := le_max_left _ _
  have hb y : s y ≤ max t v :=
    (max_le (le_min ht hv) (min_le_left _ _)).trans (min_le_max ..)
  have hK := EvidenceBounds.refreshBirthKernel M Rs hRs hs
    (t := fun _ => t) (v := fun _ => v) measurable_const measurable_const h0 hb
    (fun _ => le_max_left _ _) (fun _ => le_max_right _ _)
    (f := fun _ => f) (g := fun _ => g)
    ⟨hf.comp measurable_snd, _, fun p => bf.choose_spec p.2⟩
    ⟨hg.comp measurable_snd, _, fun p => bg.choose_spec p.2⟩
  have hi := IntegrableOn.of_bound (μ := volume) (s := Ioo 0 (min t v))
    (by simp [Real.volume_Ioo]) hK.meas.aestronglyMeasurable _ (ae_of_all _ hK.bound.choose_spec)
  apply hi.congr_fun _ measurableSet_Ioo
  intro y hy
  simp [s,min_eq_right hy.2.le,max_eq_right hy.1.le]

/-- The covariance quadratic form is nonnegative for any finite list of
terminal times and bounded Borel tests, with repetitions allowed. -/
theorem refreshXiCov_positive_semidefinite
    {H : ℝ} (k : ℕ) (t : Fin k → Icc (0 : ℝ) H) (f : Fin k → Point d → ℝ)
    (a : Fin k → ℝ) (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C) :
    0 ≤ ∑ i, ∑ j, a i * a j * refreshXiCov M Rs (t i) (f i) (t j) (f j) := by
  classical
  let U s i := refreshBackward M Rs s (t i) (f i)
  have hL (s : ℝ) (hs : 0 ≤ s) (i : Fin k) (μ : Measure (Point d)) [IsFiniteMeasure μ] :
      MemLp (U s i) 2 μ := by
    by_cases hst : s ≤ t i
    · have hreg := refreshBackwardRegular_of_model M Rs hRs H (f i) (hf i) (bf i)
          s (t i) hs hst (t i).2.2
      obtain ⟨B,hB⟩ := hreg.2.1
      exact MemLp.of_bound hreg.1.aestronglyMeasurable B (ae_of_all _ (hB s ⟨le_rfl,hst⟩))
    · change MemLp (refreshBackward M Rs s (t i) (f i)) 2 μ
      rw [refreshBackward_eq_of_le M Rs (le_of_not_ge hst)]
      exact MemLp.of_bound (hf i).aestronglyMeasurable _ (ae_of_all _ (bf i).choose_spec)
  let P i j := testCov (fun h => ∫ x, h x ∂M.prior) (U 0 i) (U 0 j)
  let B i j s := testCov (fluidLiveMean M s) (U s i) (U s j)
  let J (i j : Fin k) := Ioo 0 (min (t i : ℝ) (t j))
  let K i j := (J i j).indicator (B i j)
  have hK (i j) : Integrable (K i j) := (refreshBackwardBirthCov_integrableOn M Rs hRs
    (t i).2.1 (t j).2.1 (hf i) (hf j) (bf i) (bf j)).integrable_indicator measurableSet_Ioo
  have he (i j) : refreshXiCov M Rs (t i) (f i) (t j) (f j) = P i j + ∫ s, K i j s := by
    dsimp only [K]
    rw [integral_indicator measurableSet_Ioo]
    rfl
  have hprior := testCov_sum_nonneg M.prior (U 0) a (fun i => hL 0 le_rfl i M.prior)
  have htime (s : ℝ) : 0 ≤ ∑ i, ∑ j, a i * a j * K i j s := by
    by_cases hs : 0 < s
    · let := refreshLiveLaw_probability M hs.le
      let b (i : Fin k) := if s < t i then a i else 0
      have h := testCov_sum_nonneg (refreshLiveLaw M s) (U s) b (fun i => hL s hs.le i _)
      convert h using 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hi : s < t i <;> by_cases hj : s < t j <;>
        simp [K, J, B, b, mem_Ioo, hs, lt_min_iff, hi, hj, testCov, integral_refreshLiveLaw]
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
