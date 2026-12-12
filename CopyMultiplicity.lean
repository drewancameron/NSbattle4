module

public import RecordTies
public import PopulationBalance
public import RecordTightness
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Copies at a history-selected site and mass-level atoms (G2T.14–16) -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace NestedSampling
variable {d : ℕ}

private theorem singleton_null (D : SamplerData d) (z : Point d) :
    volume ({z} : Set (Point d)) = 0 := by
  have : NeZero d := ⟨Nat.ne_of_gt D.dim⟩
  exact measure_singleton _

/-- The one-attempt atom is precisely the rejection probability. -/
theorem metropolisKernel_atom (D : SamplerData d) (level : ℝ) (z : Point d) :
    (metropolisKernel D level z).real {z} =
      1 - ∫ y, acceptanceProbability D level z y ∂multivariateGaussian z D.S := by
  have hshift : D.proposal.map (fun e => z + e) = multivariateGaussian z D.S := by
    simp only [SamplerData.proposal, multivariateGaussian, zero_add]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hn : multivariateGaussian z D.S {z} = 0 := by
    rw [← hshift, Measure.map_apply (by fun_prop) (measurableSet_singleton z)]
    exact D.proposal_absolutelyContinuous
      ((measure_preimage_add volume z {z}).trans (singleton_null D z))
  rw [metropolisKernel_real_apply _ _ _ _ (measurableSet_singleton z),
    setIntegral_measure_zero _ hn]
  simp

/-- An endpoint at z must start at z and reject every attempt. -/
theorem metropolisKernel_pow_atom (D : SamplerData d) (level : ℝ) (m : ℕ)
    (x z : Point d) :
    ((metropolisKernel D level ^ m) x).real {z} =
      ({z} : Set (Point d)).indicator (fun _ => (1 : ℝ)) x *
        (metropolisKernel D level z).real {z} ^ m := by
  let K := metropolisKernel D level
  have off (j : ℕ) (y : Point d) (hy : y ≠ z) : (K ^ j) y {z} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_metropolisKernel_pow_notMem_or_eq D level j y {z}
      (measurableSet_singleton z) (singleton_null D z)] with u hu
    exact hu.elim id (fun h => h.symm ▸ hy)
  by_cases hx : x = z
  · subst x
    have h (j : ℕ) : (K ^ j) z {z} = (K z {z}) ^ j := by
      induction j with
      | zero =>
        change Measure.dirac z {z} = _
        simp
      | succ j ih =>
        rw [pow_succ]
        change ((K ^ j) ∘ₖ K) z {z} = _
        rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton z), pow_succ,
          ← lintegral_indicator_const (μ := K z) (measurableSet_singleton z)]
        apply lintegral_congr
        intro y
        by_cases hy : y = z
        · simp [hy, ih]
        · simp [off j y hy, hy]
    simp [measureReal_def, ← ENNReal.toReal_pow, K] at *
    exact congrArg ENNReal.toReal (h m)
  · simp [measureReal_def, ← show K = metropolisKernel D level from rfl, off m x hx, hx]

/-- Number of surviving labels at z, including every survivor tied with the victim. -/
def survivorCopies (D : SamplerData d) (n k : ℕ) (ω : Noise D n) (z : Point d) : ℝ :=
  let X := live D n ω k
  let i := victim D X (ω.2 k).1
  ∑ a : Fin (n+1), ({z} : Set (Point d)).indicator (fun _ => (1 : ℝ)) (X (i.succAbove a))

/-- G2T.14, with the site allowed to depend on the whole deletion history. -/
theorem condExp_copy (D : SamplerData d) (n k : ℕ) (Z : Noise D n → Point d)
    (hZ : Measurable[deletionSigma D n k] Z) :
    (runLaw D n)[fun ω => ({Z ω} : Set (Point d)).indicator (fun _ => (1 : ℝ))
        (birth D n ω (k+1)) | deletionSigma D n k] =ᵐ[runLaw D n]
      fun ω => survivorCopies D n k ω (Z ω) / (n+1 : ℝ) *
        (metropolisKernel D (D.likelihood (deleted D n ω (k+1))) (Z ω)).real {Z ω} ^ D.T := by
  let μ := runLaw D n
  let H := ProofPlan.deletionHistory D n k
  let Y := fun ω => birth D n ω (k+1)
  have hmH : Measurable H := measurable_fst.prodMk
    ((Measurable.of_eval fun _ => measurable_snd.eval).prodMk ((measurable_pi_apply k).comp measurable_snd).fst)
  have hmY : Measurable Y := measurable_birth D n (k+1)
  obtain ⟨z, hz, heq⟩ := hZ.exists_eq_measurable_comp
  let f : ProofPlan.DeletionHistory D n k × Point d → ℝ :=
    fun p => ({z p.1} : Set (Point d)).indicator (fun _ => (1 : ℝ)) p.2
  have hf : Measurable f := by
    change Measurable ({p : ProofPlan.DeletionHistory D n k × Point d | p.2 = z p.1}.indicator
      (fun _ => (1 : ℝ)))
    exact measurable_const.indicator (measurableSet_eq_fun measurable_snd (hz.comp measurable_fst))
  have hi : Integrable (fun ω => f (H ω, Y ω)) μ := by
    apply Integrable.of_bound (hf.comp (hmH.prodMk hmY)).aestronglyMeasurable 1
    apply ae_of_all
    intro ω
    by_cases h : Y ω = z (H ω) <;> simp [f, h]
  rw [heq]
  refine (condExp_prod_ae_eq_integral_condDistrib hmH hmY.aemeasurable hf.stronglyMeasurable hi).trans ?_
  filter_upwards [condDistrib_birth D n k] with ω hc
  let X := live D n ω k
  let i := victim D X (ω.2 k).1
  let K := metropolisKernel D (D.likelihood (X i)) ^ D.T
  let _ : IsMarkovKernel K := kernelPower_markov _ _
  let w := z (H ω)
  change (∫ y, ({w} : Set (Point d)).indicator (fun _ => (1 : ℝ)) y ∂condDistrib Y H μ (H ω)) = _
  rw [integral_indicator_const _ (measurableSet_singleton w), smul_eq_mul, mul_one,
    show condDistrib Y H μ (H ω) = (n+1 : ℝ≥0)⁻¹ • ∑ a : Fin (n+1), K (X (i.succAbove a)) from hc,
    measureReal_nnreal_smul_apply, measureReal_def, Measure.finsetSum_apply,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  simp only [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
    ← measureReal_def, K, metropolisKernel_pow_atom, ← Finset.sum_mul]
  rw [← mul_assoc, ← div_eq_inv_mul]
  rfl

/-- All records at z up to event k, including dead records. -/
def accumulatedCopies (D : SamplerData d) (n k : ℕ) (ω : Noise D n) (z : Point d) : ℝ :=
  let f := ({z} : Set (Point d)).indicator (fun _ => (1 : ℝ))
  (∑ i, f (ω.1 i)) + ∑ j ∈ Finset.range k, f (birth D n ω (j+1))

theorem accumulatedCopies_succ (D : SamplerData d) (n k : ℕ) (ω : Noise D n) (z : Point d) :
    accumulatedCopies D n (k+1) ω z = accumulatedCopies D n k ω z +
      ({z} : Set (Point d)).indicator (fun _ => (1 : ℝ)) (birth D n ω (k+1)) := by
  simp only [accumulatedCopies, Finset.sum_range_succ, add_assoc]

theorem survivorCopies_le_accumulatedCopies (D : SamplerData d) (n k : ℕ)
    (ω : Noise D n) (z : Point d) :
    survivorCopies D n k ω z ≤ accumulatedCopies D n k ω z := by
  let f := ({z} : Set (Point d)).indicator (fun _ => (1 : ℝ))
  have hf (x) : 0 ≤ f x := indicator_nonneg (fun _ _ => zero_le_one) x
  let X := live D n ω k
  let i := victim D X (ω.2 k).1
  calc
    _ ≤ ∑ l, f (X l) := by
      rw [Fin.sum_univ_succAbove (fun l => f (X l)) i]
      exact le_add_of_nonneg_left (hf _)
    _ ≤ (∑ l, f (X l)) + ∑ j ∈ Finset.range k, f (deleted D n ω (j+1)) :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hf _)
    _ = _ := liveSum_add_deletedSum D n ω k f

/-- G2T.14 upper bound, valid even for sites with no surviving labels. -/
theorem condExp_copy_le (D : SamplerData d) (n k : ℕ) (Z : Noise D n → Point d)
    (hZ : Measurable[deletionSigma D n k] Z) :
    (runLaw D n)[fun ω => ({Z ω} : Set (Point d)).indicator (fun _ => (1 : ℝ))
        (birth D n ω (k+1)) | deletionSigma D n k] ≤ᵐ[runLaw D n]
      fun ω => accumulatedCopies D n k ω (Z ω) / (n+1 : ℝ) := by
  filter_upwards [condExp_copy D n k Z hZ] with ω he
  rw [he]
  have hn : 0 ≤ survivorCopies D n k ω (Z ω) :=
    Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _
  exact (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ measureReal_nonneg measureReal_le_one)).trans
    (div_le_div_of_nonneg_right (survivorCopies_le_accumulatedCopies _ _ _ _ _) (by positivity))

theorem accumulatedCopies_bounds (D : SamplerData d) (n k : ℕ) (ω : Noise D n) (z : Point d) :
    accumulatedCopies D n k ω z ∈ Icc 0 (n + 2 + k : ℝ) := by
  let f := ({z} : Set (Point d)).indicator (fun _ => (1 : ℝ))
  have hf (x) : 0 ≤ f x := indicator_nonneg (fun _ _ => zero_le_one) x
  have hg (x) : f x ≤ 1 := by by_cases h : x = z <;> simp [f, h]
  refine ⟨add_nonneg (Finset.sum_nonneg fun _ _ => hf _) (Finset.sum_nonneg fun _ _ => hf _), ?_⟩
  calc
    _ ≤ (∑ _ : Label n, (1 : ℝ)) + ∑ _ ∈ Finset.range k, (1 : ℝ) :=
      add_le_add (Finset.sum_le_sum fun _ _ => hg _) (Finset.sum_le_sum fun _ _ => hg _)
    _ = _ := by simp [Label]

theorem measurable_birth_at_completion (D : SamplerData d) (n k : ℕ) :
    Measurable[completedFiltration D n (k+1)] (fun ω => birth D n ω (k+1)) := by
  have hX := (measurable_live_deletionHistory D n k).mono (deletionSigma_le_completed_succ D n k) le_rfl
  have he : Measurable[completedFiltration D n (k+1)] (fun ω : Noise D n => ω.2 k) :=
    ((measurable_pi_apply (Fin.last k)).comp measurable_snd).comp
      (comap_measurable (completedHistory D n (k+1)))
  exact @measurable_eventBirth d n (Noise D n) (completedFiltration D n (k+1))
    D _ _ _ hX he ((measurable_victim D n).comp (hX.prodMk he.fst))

private theorem measurable_hit {Ω : Type*} [MeasurableSpace Ω] {Z Y : Ω → Point d}
    (hZ : Measurable Z) (hY : Measurable Y) :
    Measurable (fun ω => ({Z ω} : Set (Point d)).indicator (fun _ => (1 : ℝ)) (Y ω)) := by
  change Measurable ({ω | Y ω = Z ω}.indicator (fun _ => (1 : ℝ)))
  exact measurable_const.indicator (measurableSet_eq_fun hY hZ)

theorem measurable_accumulatedCopies (D : SamplerData d) (n k : ℕ) (Z : Noise D n → Point d)
    (hZ : Measurable[completedFiltration D n k] Z) :
    Measurable[completedFiltration D n k] (fun ω => accumulatedCopies D n k ω (Z ω)) := by
  apply Measurable.add
  · refine Finset.measurable_fun_sum _ fun i _ => @measurable_hit d _ (completedFiltration D n k) Z _ hZ ?_
    change Measurable[completedFiltration D n k]
      ((fun p : (Label n → Point d) × (Fin k → EventNoise D n) => p.1 i) ∘ completedHistory D n k)
    exact ((measurable_pi_apply i).comp measurable_fst).comp
      (comap_measurable (completedHistory D n k))
  · refine Finset.measurable_fun_sum _ fun j hj => @measurable_hit d _ (completedFiltration D n k) Z _ hZ ?_
    exact (measurable_birth_at_completion D n j).mono
      ((completedFiltration D n).mono (Finset.mem_range.mp hj)) le_rfl

open Real in
theorem integrable_exp_accumulatedCopies (D : SamplerData d) (n k : ℕ) (Z : Noise D n → Point d)
    (hZ : Measurable[completedFiltration D n k] Z) {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun ω => exp (u * accumulatedCopies D n k ω (Z ω))) (runLaw D n) := by
  have h := (measurable_accumulatedCopies D n k Z hZ).mono ((completedFiltration D n).le _) le_rfl
  apply Integrable.of_bound (h.const_mul u).exp.aestronglyMeasurable (exp (u * (n + 2 + k)))
  apply ae_of_all
  intro ω
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (accumulatedCopies_bounds _ _ _ _ _).2 hu)

open Real in
/-- A single exponential-moment step. The exponent at the earlier event is w. -/
theorem setIntegral_exp_accumulatedCopies_succ_le (D : SamplerData d) (n k : ℕ)
    (Z : Noise D n → Point d) (hZ : Measurable[completedFiltration D n k] Z)
    {E : Set (Noise D n)} (hE : MeasurableSet[completedFiltration D n k] E)
    {u w : ℝ} (hu : 0 ≤ u) (hw : u + (exp u - 1) / (n + 1 : ℝ) ≤ w) :
    (∫ ω in E, exp (u * accumulatedCopies D n (k+1) ω (Z ω)) ∂runLaw D n) ≤
      ∫ ω in E, exp (w * accumulatedCopies D n k ω (Z ω)) ∂runLaw D n := by
  let μ := runLaw D n
  have hG := (deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _)
  have hZG := hZ.mono (completed_le_deletionSigma D n k) le_rfl
  let A := fun ω => accumulatedCopies D n k ω (Z ω)
  let f := fun ω => exp (u * A ω)
  let g := fun ω => f ω * (exp u - 1)
  let B := fun ω => ({Z ω} : Set (Point d)).indicator (fun _ => (1 : ℝ)) (birth D n ω (k+1))
  have hi : Integrable B μ := by
    apply Integrable.of_bound (measurable_hit (hZG.mono hG le_rfl)
      (measurable_birth D n (k+1))).aestronglyMeasurable 1
    apply ae_of_all
    intro ω
    by_cases h : birth D n ω (k+1) = Z ω <;> simp [h]
  have hf : Measurable[deletionSigma D n k] f := (((measurable_accumulatedCopies D n k Z hZ).mono
    (completed_le_deletionSigma D n k) le_rfl).const_mul u).exp
  have hfi : Integrable f μ := integrable_exp_accumulatedCopies D n k Z hZ hu
  have hEq : (fun ω => exp (u * accumulatedCopies D n (k+1) ω (Z ω))) = f + g * B := by
    ext ω
    rw [accumulatedCopies_succ, mul_add, exp_add]
    by_cases h : birth D n ω (k+1) = Z ω <;> simp [h, f, g, B, A]; ring
  have htot := integrable_exp_accumulatedCopies D n (k+1) Z
    (hZ.mono ((completedFiltration D n).mono k.le_succ) le_rfl) hu
  rw [hEq] at htot ⊢
  have hgb : Integrable (g * B) μ := by simpa using htot.sub hfi
  have he := condExp_mul_of_stronglyMeasurable_left
    (hf.mul_const (exp u - 1)).stronglyMeasurable hgb hi
  have hc : 0 ≤ exp u - 1 := sub_nonneg.mpr (one_le_exp_iff.mpr hu)
  have hw0 : 0 ≤ w := (add_nonneg hu (div_nonneg hc (by positivity))).trans hw
  rw [← setIntegral_condExp hG htot (completed_le_deletionSigma D n k _ hE)]
  apply integral_mono_ae integrable_condExp.integrableOn
    (integrable_exp_accumulatedCopies D n k Z hZ hw0).integrableOn
  apply ae_restrict_of_ae
  filter_upwards [condExp_add hfi hgb (deletionSigma D n k), he, condExp_copy_le D n k Z hZG] with ω ha hb hd
  rw [ha, Pi.add_apply, condExp_of_stronglyMeasurable hG hf.stronglyMeasurable hfi, hb, Pi.mul_apply]
  have ha0 : 0 ≤ A ω := (accumulatedCopies_bounds _ _ _ _ _).1
  calc
    _ ≤ f ω + g ω * (A ω / (n+1 : ℝ)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hd (mul_nonneg (exp_pos _).le hc)) _
    _ = f ω * ((exp u - 1) / (n+1 : ℝ) * A ω + 1) := by unfold g; ring
    _ ≤ f ω * exp ((exp u - 1) / (n+1 : ℝ) * A ω) :=
      mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
    _ ≤ _ := by
      unfold f
      rw [← exp_add, ← add_mul]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw ha0)

open Real

/-- The G2T.15 exponent evaluated at the elapsed time in units of N−1. -/
def copyExponent (t : ℝ) := -log (1 - exp (-t) / 2)

theorem copyExponent_pos {t : ℝ} (ht : 0 ≤ t) : 0 < copyExponent t := by
  have h := exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  exact neg_pos.mpr (log_neg (by linarith) (by linarith [exp_pos (-t)]))

theorem copyExponent_antitone {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    copyExponent t ≤ copyExponent s := by
  have h := exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  exact neg_le_neg (log_le_log (by linarith) (by linarith [exp_le_exp.mpr (neg_le_neg hst)]))

private theorem copyExponent_step (n k : ℕ) :
    copyExponent (((k : ℝ) + 1) / (n+1)) +
      (exp (copyExponent (((k : ℝ) + 1) / (n+1))) - 1) / (n + 1) ≤
        copyExponent ((k : ℝ) / (n+1)) := by
  let m := (n : ℝ) + 1
  let a := exp (-((k : ℝ) / m)) / 2
  let b := exp (-(((k : ℝ) + 1) / m)) / 2
  have hm : 0 < m := by unfold m; positivity
  have ha : 0 < 1 - a := by
    unfold a
    linarith [exp_le_one_iff.mpr (neg_nonpos.mpr (show 0 ≤ (k : ℝ) / m by positivity))]
  have hb : 0 < 1 - b := by
    unfold b
    linarith [exp_le_one_iff.mpr (neg_nonpos.mpr (show 0 ≤ ((k : ℝ) + 1) / m by positivity))]
  have hab : b * (1 / m + 1) ≤ a := by
    apply (mul_le_mul_of_nonneg_left (add_one_le_exp (1 / m)) (show 0 ≤ b by unfold b; positivity)).trans
    unfold b a
    rw [div_mul_eq_mul_div, ← exp_add, show -(((k : ℝ) + 1) / m) + 1 / m = -(k / m) by ring]
  have hl := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at hl
  change -log (1-b) + (exp (-log (1-b)) - 1) / m ≤ -log (1-a)
  rw [exp_neg, exp_log hb]
  have h : (1-a) / (1-b) - 1 + ((1-b)⁻¹ - 1) / m ≤ 0 := by
    field_simp
    field_simp at hab
    nlinarith
  linarith

/-- G2T.15 in conditional integral form. E can be any event known at creation
on which the site has at most one record. No conditioning on future survival. -/
theorem setIntegral_exp_accumulatedCopies_le (D : SamplerData d) (n τ J : ℕ)
    (hτ : τ ≤ J) (Z : Noise D n → Point d) (hZ : Measurable[completedFiltration D n τ] Z)
    {E : Set (Noise D n)} (hE : MeasurableSet[completedFiltration D n τ] E)
    (hstart : ∀ᵐ ω ∂runLaw D n, ω ∈ E → accumulatedCopies D n τ ω (Z ω) ≤ 1) :
    (∫ ω in E, exp (copyExponent ((J : ℝ) / (n+1)) * accumulatedCopies D n J ω (Z ω))
      ∂runLaw D n) ≤ 2 * (runLaw D n).real E := by
  induction J, hτ using Nat.le_induction with
  | base =>
    have hp := (copyExponent_pos (show 0 ≤ (τ : ℝ) / (n+1) by positivity)).le
    have h0 : exp (copyExponent 0) = 2 := by
      unfold copyExponent
      rw [exp_neg, neg_zero, exp_zero, exp_log (by norm_num : (0:ℝ) < 1 - 1 / 2)]
      norm_num
    calc
      _ ≤ ∫ _ in E, (2 : ℝ) ∂runLaw D n := by
        apply integral_mono_ae (integrable_exp_accumulatedCopies D n τ Z hZ hp).integrableOn
          (integrable_const _)
        filter_upwards [ae_restrict_of_ae hstart,
          ae_restrict_mem ((completedFiltration D n).le τ E hE)] with ω hs he
        rw [← h0]
        exact exp_le_exp.mpr ((mul_le_of_le_one_right hp (hs he)).trans
          (copyExponent_antitone le_rfl (by positivity)))
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  | succ k hk ih =>
    have hm := (completedFiltration D n).mono hk
    rw [Nat.cast_succ]
    exact (setIntegral_exp_accumulatedCopies_succ_le D n k Z (hZ.mono hm le_rfl)
      (hm E hE) (copyExponent_pos (by positivity)).le (copyExponent_step n k)).trans ih

/-- G2T.15 conditional tail on E, for any time budget t ≥ J/(N−1). -/
theorem accumulatedCopies_tail (D : SamplerData d) (n τ J : ℕ)
    (hτ : τ ≤ J) (Z : Noise D n → Point d) (hZ : Measurable[completedFiltration D n τ] Z)
    {E : Set (Noise D n)} (hE : MeasurableSet[completedFiltration D n τ] E)
    (hstart : ∀ᵐ ω ∂runLaw D n, ω ∈ E → accumulatedCopies D n τ ω (Z ω) ≤ 1)
    {t : ℝ} (ht : (J : ℝ) / (n+1) ≤ t) (y : ℝ) :
    (runLaw D n).real ({ω | y ≤ accumulatedCopies D n J ω (Z ω)} ∩ E) ≤
      2 * exp (-copyExponent t * y) * (runLaw D n).real E := by
  let μ := runLaw D n
  let A := fun ω => accumulatedCopies D n J ω (Z ω)
  have hj : 0 ≤ (J : ℝ) / (n+1) := by positivity
  have hi := (integrable_exp_accumulatedCopies D n J Z
    (hZ.mono ((completedFiltration D n).mono hτ) le_rfl) (copyExponent_pos hj).le).integrableOn (s := E)
  have h := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le) hi
    (exp (copyExponent t * y))).trans (setIntegral_exp_accumulatedCopies_le D n τ J hτ Z hZ hE hstart)
  rw [measureReal_restrict_apply' ((completedFiltration D n).le τ E hE)] at h
  rw [neg_mul, exp_neg, show 2 * (exp (copyExponent t * y))⁻¹ * μ.real E =
    (2 * μ.real E) / exp (copyExponent t * y) by ring, le_div_iff₀' (exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono
    (inter_subset_inter (fun ω hω => exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (show y ≤ A ω from hω)
      (copyExponent_pos (hj.trans ht)).le).trans
        (mul_le_mul_of_nonneg_right (copyExponent_antitone hj ht) (accumulatedCopies_bounds _ _ _ _ _).1))) (Subset.refl E)))
     (exp_pos _).le) h

private theorem no_prior_copies (D : SamplerData d) (n k : ℕ) (ω : Noise D n)
    {z : Point d} (hz : z ∉ recordedSites D n ω k) :
    accumulatedCopies D n k ω z = 0 := by
  have hi (i) : ω.1 i ≠ z := fun h => hz (Or.inl ⟨i, h⟩)
  have hj (j) (h : j ∈ Finset.range k) : birth D n ω (j+1) ≠ z :=
    fun he => hz (Or.inr ⟨j, Finset.mem_range.mp h, he⟩)
  unfold accumulatedCopies
  dsimp only
  rw [Finset.sum_eq_zero (fun i _ => by simp [hi i]),
    Finset.sum_eq_zero (fun j h => by simp [hj j h]), zero_add]

/-- G2T.15, union over initial labels and the first occurrence of each birth site. -/
theorem max_accumulatedCopies_tail (M : Model d) (n J : ℕ)
    {t : ℝ} (ht : (J : ℝ) / (n+1) ≤ t) (y : ℝ) :
    let D := M.toSamplerData
    (runLaw D n).real {ω | ∃ z ∈ recordedSites D n ω J, y ≤ accumulatedCopies D n J ω z} ≤
      2 * (n + 2 + J : ℝ) * exp (-copyExponent t * y) := by
  let D := M.toSamplerData
  let μ := runLaw D n
  let c := 2 * exp (-copyExponent t * y)
  let S (k : ℕ) := {ω | ∃ z ∈ recordedSites D n ω k, y ≤ accumulatedCopies D n J ω z}
  have main (k : ℕ) (hk : k ≤ J) : μ.real (S k) ≤ ((n : ℝ) + 2 + k) * c := by
    induction k with
    | zero =>
      let A (i : Label n) := {ω : Noise D n | y ≤ accumulatedCopies D n J ω (ω.1 i)}
      have ha (i : Label n) : μ.real (A i) ≤ c := by
        have hi : Measurable[completedFiltration D n 0] (fun ω : Noise D n => ω.1 i) := by
          change Measurable[completedFiltration D n 0]
            ((fun p : (Label n → Point d) × (Fin 0 → EventNoise D n) => p.1 i) ∘ completedHistory D n 0)
          exact ((measurable_pi_apply i).comp measurable_fst).comp (comap_measurable _)
        have hs : ∀ᵐ ω ∂μ, ω ∈ (univ : Set (Noise D n)) → accumulatedCopies D n 0 ω (ω.1 i) ≤ 1 := by
          filter_upwards [ae_injective_initial_mass M n] with ω hω
          intro _
          simp only [accumulatedCopies, Finset.range_zero, Finset.sum_empty, add_zero]
          rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ h => by
            have hn : ω.1 j ≠ ω.1 i := fun he => h (hω (congrArg M.mass he))
            simp [hn])]
          simp
        simpa only [inter_univ, probReal_univ, mul_one] using
          accumulatedCopies_tail D n 0 J hk _ hi MeasurableSet.univ hs ht y
      have hsub : S 0 ⊆ ⋃ i, A i := by
        rintro ω ⟨z, (⟨i, rfl⟩ | ⟨j, hj, _⟩), h⟩
        · exact mem_iUnion.mpr ⟨i, h⟩
        · exact (Nat.not_lt_zero j hj).elim
      calc
        _ ≤ μ.real (⋃ i, A i) := measureReal_mono hsub
        _ ≤ ∑ i, μ.real (A i) := measureReal_iUnion_fintype_le A
        _ ≤ ∑ _ : Label n, c := Finset.sum_le_sum fun i _ => ha i
        _ = _ := by simp [Label]
    | succ k ih =>
      let Z := fun ω => birth D n ω (k+1)
      let E := {ω | accumulatedCopies D n (k+1) ω (Z ω) ≤ 1}
      let B := {ω | y ≤ accumulatedCopies D n J ω (Z ω)} ∩ E
      have hZ := measurable_birth_at_completion D n k
      have hE : MeasurableSet[completedFiltration D n (k+1)] E :=
        measurableSet_le (measurable_accumulatedCopies D n (k+1) Z hZ) measurable_const
      have hb : μ.real B ≤ c :=
        (accumulatedCopies_tail D n (k+1) J hk Z hZ hE (ae_of_all _ fun _ h => h) ht y).trans
          (mul_le_of_le_one_right (by positivity) measureReal_le_one)
      have hsub : S (k+1) ⊆ S k ∪ B := by
        rintro ω ⟨z, hz, hy⟩
        by_cases ho : z ∈ recordedSites D n ω k
        · exact Or.inl ⟨z, ho, hy⟩
        rw [recordedSites_succ] at hz
        have he : z = Z ω := (mem_insert_iff.mp hz).resolve_right ho
        subst z
        refine Or.inr ⟨hy, ?_⟩
        change accumulatedCopies D n (k+1) ω (Z ω) ≤ 1
        rw [accumulatedCopies_succ, no_prior_copies D n k ω ho]
        simp [Z]
      calc
        _ ≤ μ.real (S k ∪ B) := measureReal_mono hsub
        _ ≤ μ.real (S k) + μ.real B := measureReal_union_le _ _
        _ ≤ ((n : ℝ) + 2 + k) * c + c := add_le_add (ih (k.le_succ.trans hk)) hb
        _ = _ := by push_cast; ring
  exact (main J le_rfl).trans (by unfold c; exact le_of_eq (by ring))

/-- G2T.15 at the manuscript horizon J = ⌈NH⌉. -/
theorem max_accumulatedCopies_tail_horizon (M : Model d) (n : ℕ)
    {H : ℝ} (hH : 0 ≤ H) (y : ℝ) :
    let D := M.toSamplerData
    let J := ⌈((n : ℝ) + 2) * H⌉₊
    (runLaw D n).real {ω | ∃ z ∈ recordedSites D n ω J, y ≤ accumulatedCopies D n J ω z} ≤
      2 * (n + 2 + J : ℝ) * exp (-copyExponent (2 * H + 1) * y) := by
  apply max_accumulatedCopies_tail
  rw [div_le_iff₀ (by positivity)]
  have hc := Nat.ceil_lt_add_one (show 0 ≤ ((n : ℝ) + 2) * H by positivity)
  nlinarith [show 0 ≤ (n : ℝ) * H by positivity]

/-- On the single-site event, each occupied level counts every physical
occurrence, including copies of since-deleted particles. -/
theorem recordMean_mass_atom (M : Model d) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ J, ∀ z ∈ recordedSites M.toSamplerData n ω J,
      recordMean M n ω J ({x | M.mass x = M.mass z}.indicator 1) =
        accumulatedCopies M.toSamplerData n J ω z / population n := by
  let D := M.toSamplerData
  filter_upwards [ae_injOn_mass_recordedSites M n] with ω hinj
  intro J z hz
  have hh (x : Point d) (hx : x ∈ recordedSites D n ω J) :
      ({x | M.mass x = M.mass z}.indicator (1 : Point d → ℝ)) x =
        ({z} : Set (Point d)).indicator (fun _ => (1 : ℝ)) x := by
    by_cases he : x = z
    · simp [he]
    · have hn : M.mass x ≠ M.mass z := fun h => he (hinj J hx hz h)
      simp [hn, he]
  unfold recordMean liveMean population accumulatedCopies
  simp only [live, ← add_div]
  exact congrArg (· / (n+2 : ℝ)) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ => hh _ (Or.inl ⟨i, rfl⟩))
    (Finset.sum_congr rfl fun j hj => hh _ (Or.inr ⟨j, Finset.mem_range.mp hj, rfl⟩)))

/-- G2T.16 as simultaneous equality of all upper-level events, including
equality at the threshold. No exceptional set depends on J, y, or the level. -/
theorem recordMean_mass_atom_iff (M : Model d) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ J (y : ℝ),
      (∃ j ≤ J, ∃ a : ℝ, y / population n ≤ recordMean M n ω j ({x | M.mass x = a}.indicator 1)) ↔
      ∃ z ∈ recordedSites M.toSamplerData n ω J,
        y ≤ accumulatedCopies M.toSamplerData n J ω z := by
  let D := M.toSamplerData
  have hN : 0 < population n := by unfold population; positivity
  filter_upwards [recordMean_mass_atom M n] with ω hω
  intro J y
  constructor
  · rintro ⟨j, hj, a, hy⟩
    let f := {x | M.mass x = a}.indicator (1 : Point d → ℝ)
    have hf : 0 ≤ f := fun x => indicator_nonneg (fun _ _ => zero_le_one) x
    have hJ := hy.trans (monotone_recordMean M n ω hf hj)
    by_cases ho : ∃ z ∈ recordedSites D n ω J, M.mass z = a
    · obtain ⟨z, hz, rfl⟩ := ho
      exact ⟨z, hz, (div_le_div_iff_of_pos_right hN).mp (hJ.trans_eq (hω J z hz))⟩
    have hn (x) (hx : x ∈ recordedSites D n ω J) : f x = 0 :=
      indicator_of_notMem (show x ∉ {x | M.mass x = a} from fun h => ho ⟨x, hx, h⟩) _
    have hzero : recordMean M n ω J f = 0 := by
      unfold recordMean liveMean
      rw [live, Finset.sum_eq_zero (fun i _ => hn _ (Or.inl ⟨i, rfl⟩)),
        Finset.sum_eq_zero (fun j hj => hn _ (Or.inr ⟨j, Finset.mem_range.mp hj, rfl⟩))]
      simp
    have hle := (div_le_iff₀ hN).mp (hJ.trans_eq hzero)
    rw [zero_mul] at hle
    exact ⟨ω.1 0, Or.inl ⟨0, rfl⟩, hle.trans (accumulatedCopies_bounds _ _ _ _ _).1⟩
  · rintro ⟨z, hz, hy⟩
    exact ⟨J, le_rfl, M.mass z, (div_le_div_of_nonneg_right hy hN.le).trans_eq (hω J z hz).symm⟩

/-- A single probability bound over all completed events and all mass levels. -/
theorem recordMean_mass_atom_tail (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H) (y : ℝ) :
    let J := ⌈population n * H⌉₊
    (runLaw M.toSamplerData n).real {ω | ∃ j ≤ J, ∃ a : ℝ, y / population n ≤
      recordMean M n ω j ({x | M.mass x = a}.indicator 1)} ≤
        2 * (population n + J : ℝ) * exp (-copyExponent (2 * H + 1) * y) := by
  refine le_trans (le_of_eq (measureReal_congr ?_)) (max_accumulatedCopies_tail_horizon M n hH y)
  filter_upwards [recordMean_mass_atom_iff M n] with ω hω
  exact propext (hω _ y)

open Filter
open scoped Topology

/-- G2T.16 with an explicit constant: the probability that any level at any
event up to ⌈NH⌉ has weight at least (2/λ_H) log N / N tends to zero. -/
theorem tendsto_recordMean_mass_atom_log_rate (M : Model d) {H : ℝ} (hH : 0 ≤ H) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real
      {ω | ∃ j ≤ ⌈population n * H⌉₊, ∃ a : ℝ,
        (2 / copyExponent (2 * H + 1)) * log (population n) / population n ≤
          recordMean M n ω j ({x | M.mass x = a}.indicator 1)}) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => (2 * (H + 2)) / population n) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop) _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => measureReal_nonneg)
  intro n
  let N := population n
  have hN : 0 < N := by unfold N population; positivity
  have hN1 : 1 ≤ N := by unfold N population; linarith [Nat.cast_nonneg (α := ℝ) n]
  let u := copyExponent (2 * H + 1)
  have hu : 0 < u := copyExponent_pos (by positivity)
  refine (recordMean_mass_atom_tail M n hH ((2 / u) * log N)).trans ?_
  have he : exp (-u * (2 / u * log N)) = (N * N)⁻¹ := by
    rw [show -u * (2 / u * log N) = -(log N + log N) by field_simp; ring,
      exp_neg, exp_add, exp_log hN]
  change 2 * (N + ⌈N * H⌉₊ : ℝ) * exp (-u * (2 / u * log N)) ≤ 2 * (H + 2) / N
  rw [he, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hN]
  have hc := Nat.ceil_lt_add_one (show 0 ≤ N * H by positivity)
  nlinarith [mul_le_mul_of_nonneg_right (show (⌈N * H⌉₊ : ℝ) ≤ N * H + N by linarith) hN.le]

end NestedSampling
