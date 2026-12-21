module
public import ParticleSeed
public import Mathlib.Probability.Martingale.OptionalStopping

/-! # An exact check of the survivor draw

A survivor code j means the j-th slot after omitting the victim. A group is
represented by its indicator. Fractional scores in [0,1] also work. The group
and signed bet can use the past and the fresh order but must precede the draw.
This tests uniform seed selection alone. No reversibility or mixing is used.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d n : ℕ} {M : Model d}

structure SeedAudit (M : Model d) (n : ℕ) where
  score : ℕ → Noise M.toSamplerData n → Fin (n+1) → ℝ
  bet : ℕ → Noise M.toSamplerData n → ℝ
  predictable_score : ∀ k, Measurable[deletionSigma M.toSamplerData n k] (score k)
  predictable_bet : ∀ k, Measurable[deletionSigma M.toSamplerData n k] (bet k)
  score_mem : ∀ k ω j, score k ω j ∈ Icc 0 1
  bet_le : ∀ k ω, |bet k ω| ≤ 1

namespace SeedAudit
variable (A : SeedAudit M n)

def share (k : ℕ) (ω : Noise M.toSamplerData n) := (∑ j, A.score k ω j) / (n+1:ℝ)

def factor (k : ℕ) (ω : Noise M.toSamplerData n) (j : Fin (n+1)) :=
  1 + A.bet k ω * (A.score k ω j - A.share k ω)

/-- Wealth after k completed draws, starting at one. -/
def wealth (k : ℕ) (ω : Noise M.toSamplerData n) :=
  ∏ i ∈ Finset.range k, A.factor i ω (ω.2 i).2.1

@[simp] theorem wealth_zero (ω : Noise M.toSamplerData n) : A.wealth 0 ω = 1 := by
  simp [wealth]

theorem wealth_succ (k : ℕ) (ω : Noise M.toSamplerData n) :
    A.wealth (k+1) ω = A.wealth k ω * A.factor k ω (ω.2 k).2.1 :=
  Finset.prod_range_succ _ _

theorem factor_mem (k : ℕ) (ω : Noise M.toSamplerData n) (j : Fin (n+1)) :
    A.factor k ω j ∈ Icc 0 2 := by
  have hl : 0 ≤ A.share k ω := div_nonneg
    (Finset.sum_nonneg fun i _ => (A.score_mem k ω i).1) (by positivity)
  have hu : A.share k ω ≤ 1 := by
    rw [share, div_le_iff₀ (by positivity)]
    exact (Finset.sum_le_sum (fun i _ => (A.score_mem k ω i).2)).trans_eq (by simp)
  have he : |A.bet k ω * (A.score k ω j - A.share k ω)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (A.bet_le k ω) (show |A.score k ω j - A.share k ω| ≤ 1 from
      abs_le.mpr ⟨by linarith [(A.score_mem k ω j).1], by linarith [(A.score_mem k ω j).2]⟩)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  unfold factor
  exact ⟨by linarith [(abs_le.mp he).1],by linarith [(abs_le.mp he).2]⟩

theorem wealth_mem (k : ℕ) (ω : Noise M.toSamplerData n) :
    A.wealth k ω ∈ Icc 0 (2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [wealth_succ, pow_succ]
    have h := A.factor_mem k ω (ω.2 k).2.1
    exact ⟨mul_nonneg ih.1 h.1,mul_le_mul ih.2 h.2 h.1 (by positivity)⟩

theorem measurable_factor (k : ℕ) :
    Measurable[deletionSigma M.toSamplerData n k] (A.factor k) := by
  let _ : MeasurableSpace (Noise M.toSamplerData n) := deletionSigma M.toSamplerData n k
  have h j := (measurable_pi_apply j).comp (A.predictable_score k)
  exact Measurable.of_eval fun j => measurable_const.add ((A.predictable_bet k).mul
    ((h j).sub ((Finset.measurable_fun_sum _ fun i _ => h i).div_const _)))

theorem measurable_wealth (k : ℕ) :
    Measurable[completedFiltration M.toSamplerData n k] (A.wealth k) := by
  induction k with
  | zero => simp only [show A.wealth 0 = fun _ => 1 from funext A.wealth_zero]; exact measurable_const
  | succ k ih =>
    have he : Measurable[completedFiltration M.toSamplerData n (k+1)]
        (fun ω : Noise M.toSamplerData n => ω.2 k) :=
      ((measurable_pi_apply (Fin.last k)).comp measurable_snd).comp
        (comap_measurable (completedHistory M.toSamplerData n (k+1)))
    rw [show A.wealth (k+1) = _ from funext (A.wealth_succ k)]
    exact (ih.mono ((completedFiltration M.toSamplerData n).mono k.le_succ) le_rfl).mul
      ((measurable_from_prod_countable_left (f := fun p : (Fin (n+1) → ℝ) × Fin (n+1) =>
        p.1 p.2) measurable_pi_apply).comp
        (((A.measurable_factor k).mono (deletionSigma_le_completed_succ M.toSamplerData n k)
          le_rfl).prodMk he.snd.fst))

theorem integrable_wealth (k : ℕ) :
    Integrable (A.wealth k) (runLaw M.toSamplerData n) :=
  Integrable.of_bound ((A.measurable_wealth k).mono ((completedFiltration M.toSamplerData n).le _)
    le_rfl).aestronglyMeasurable (2^k) (ae_of_all _ fun ω =>
      (Real.norm_of_nonneg (A.wealth_mem k ω).1).trans_le (A.wealth_mem k ω).2)

theorem condExp_wealth (k : ℕ) :
    (runLaw M.toSamplerData n)[A.wealth (k+1) | deletionSigma M.toSamplerData n k]
      =ᵐ[runLaw M.toSamplerData n] A.wealth k := by
  let F ω j := A.wealth k ω * A.factor k ω j
  have hm : Measurable[deletionSigma M.toSamplerData n k] F := by
    let _ : MeasurableSpace (Noise M.toSamplerData n) := deletionSigma M.toSamplerData n k
    exact Measurable.of_eval fun j => ((A.measurable_wealth k).mono
      (completed_le_deletionSigma M.toSamplerData n k) le_rfl).mul
      ((measurable_pi_apply j).comp (A.measurable_factor k))
  have hb ω j : |F ω j| ≤ 2^k * 2 := by
    have h := A.wealth_mem k ω
    have g := A.factor_mem k ω j
    unfold F; rw [abs_of_nonneg (mul_nonneg h.1 g.1)]
    exact mul_le_mul h.2 g.2 g.1 (by positivity)
  filter_upwards [condExp_seedCode M n k F hm hb] with ω h
  rw [show A.wealth (k+1) = _ from funext (A.wealth_succ k), h]
  unfold F factor share
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ (by positivity : (n+1:ℝ) ≠ 0)]
  field_simp
  ring

theorem martingale : Martingale A.wealth (completedFiltration M.toSamplerData n)
    (runLaw M.toSamplerData n) := by
  apply martingale_nat (fun k => (A.measurable_wealth k).stronglyMeasurable) A.integrable_wealth
  intro k
  have hm := (deletionSigma_le_completed_succ M.toSamplerData n k).trans
    ((completedFiltration M.toSamplerData n).le _)
  symm
  refine (condExp_condExp_of_le (completed_le_deletionSigma M.toSamplerData n k) hm).symm.trans ?_
  refine (condExp_congr_ae (A.condExp_wealth k)).trans ?_
  exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable
    ((completedFiltration M.toSamplerData n).le _) (A.measurable_wealth k).stronglyMeasurable
    (A.integrable_wealth k))

theorem integral_wealth (k : ℕ) : ∫ ω, A.wealth k ω ∂runLaw M.toSamplerData n = 1 := by
  have h := (integral_congr_ae (A.martingale.condExp_ae_eq (Nat.zero_le k)))
  rw [integral_condExp ((completedFiltration M.toSamplerData n).le _)] at h
  exact h.trans (by simp)

open scoped NNReal ENNReal

private theorem ville {X : ℕ → Noise M.toSamplerData n → ℝ}
    (hm : Martingale X (completedFiltration M.toSamplerData n) (runLaw M.toSamplerData n))
    (hn : 0 ≤ X) (he : ∀ k, ∫ ω, X k ω ∂runLaw M.toSamplerData n = 1)
    {a : ℝ≥0} (ha : 0 < a) :
    runLaw M.toSamplerData n {ω | ∃ k, (a : ℝ) ≤ X k ω} ≤ (a : ℝ≥0∞)⁻¹ := by
  let B (K : ℕ) := {ω | ∃ k ≤ K, (a : ℝ) ≤ X k ω}
  have hb : Monotone B := by
    intro K J h ω hω
    obtain ⟨k,hk,he'⟩ := hω
    exact ⟨k,hk.trans h,he'⟩
  have hu : {ω | ∃ k, (a : ℝ) ≤ X k ω} = ⋃ K, B K := by
    ext ω
    simp [B]
    exact ⟨fun ⟨k,hk⟩ => ⟨k,k,le_rfl,hk⟩,fun ⟨_,k,_,hk⟩ => ⟨k,hk⟩⟩
  rw [hu, hb.measure_iUnion]
  refine iSup_le fun K => ?_
  rw [← one_div, ENNReal.le_div_iff_mul_le (by simp [ha.ne']) (by simp), mul_comm]
  have hB : B K = {ω | (a : ℝ) ≤ (Finset.range (K+1)).sup' Finset.nonempty_range_add_one
      fun k => X k ω} := by
    ext ω
    simp [B,Finset.le_sup'_iff]
  rw [hB]
  apply (maximal_ineq hm.submartingale hn K).trans
  refine (ENNReal.ofReal_le_ofReal ((setIntegral_le_integral (hm.integrable K)
    (ae_of_all _ (hn K))).trans_eq (he K))).trans_eq ?_
  simp

/-- For a threshold a>0, the probability of ever reaching a is at most 1/a. -/
theorem ever_cross {a : ℝ≥0} (ha : 0 < a) :
    runLaw M.toSamplerData n {ω | ∃ k, (a : ℝ) ≤ A.wealth k ω} ≤ (a : ℝ≥0∞)⁻¹ :=
  ville A.martingale (fun k ω => (A.wealth_mem k ω).1) A.integral_wealth ha

/-- A fixed mixture includes the two-sided test with positive and negative bets. -/
theorem mixture_ever_cross {ι : Type*} [Fintype ι] (plans : ι → SeedAudit M n) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) {a : ℝ≥0} (ha : 0 < a) :
    runLaw M.toSamplerData n {ω | ∃ k, (a : ℝ) ≤ ∑ i, w i * (plans i).wealth k ω} ≤
      (a : ℝ≥0∞)⁻¹ := by
  classical
  have hm (s : Finset ι) : Martingale (∑ i ∈ s, w i • (plans i).wealth)
      (completedFiltration M.toSamplerData n) (runLaw M.toSamplerData n) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact martingale_zero (E := ℝ) _ _
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact ((plans i).martingale.smul (w i)).add ih
  have h : Martingale (fun k ω => ∑ i, w i * (plans i).wealth k ω)
      (completedFiltration M.toSamplerData n) (runLaw M.toSamplerData n) := by
    convert hm Finset.univ using 1
    ext k ω
    simp [Finset.sum_apply]
  apply ville h _ _ ha
  · exact fun k ω => Finset.sum_nonneg fun i _ => mul_nonneg (hw i) ((plans i).wealth_mem k ω).1
  · intro k
    rw [integral_finsetSum _ (fun i _ => ((plans i).integrable_wealth k).const_mul _)]
    simp [integral_const_mul,integral_wealth,hs]

end SeedAudit
end ParticleReview
