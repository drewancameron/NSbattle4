module

public import ParticleWideInnovation
public import ParticleGrowingExpectation

/-! # Short-time record means on the growing-batch rows

G2T.19 removes the birth innovations also on an event determined by
initialization. Testing on the negative initial half-space gives a
one-sided bound without any anti-concentration assumption on births. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling EvidenceBounds
open scoped Topology
namespace ParticleReview.Growing.Wide
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem integrable_centered (k : Width n) (j : ℕ) {f : Point d → ℝ} (hf : BB f) :
    Integrable (fun ω => centeredRecord S k ω j f) (runLaw M k) :=
  ((integrable_recordMean S k j hf).sub (integrable_const _)).const_mul _

theorem abs_setIntegral_le_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (h : MemLp X 2 P) (A : Set Ω) :
    |∫ ω in A, X ω ∂P| ≤ lpNorm X 2 P := by
  have hi := (h.integrable (by norm_num)).norm
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply (setIntegral_le_integral hi (ae_of_all _ fun ω => norm_nonneg _)).trans
  rw [← lpNorm_one_eq_integral_norm h.aestronglyMeasurable]
  exact ENNReal.toReal_mono h.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

theorem mean_step (k : Width n) (j : ℕ) {f : Point d → ℝ} (hf : BB f)
    (hi : Integrable (fun ω => predictiveDrift S k ω j f) (runLaw M k))
    {A : Set (Noise M k)} (hA : MeasurableSet[childFiltration M k 0] A) :
    (∫ ω in A, centeredRecord S k ω (j+1) f ∂runLaw M k) -
      (∫ ω in A, centeredRecord S k ω j f ∂runLaw M k) =
      fraction k * ∫ ω in A, predictiveDrift S k ω j f ∂runLaw M k := by
  have hI i := integrable_innovation S k j i hf
  have hz i : (∫ ω in A, innovation S k j i f ω ∂runLaw M k) = 0 := by
    have ha := (childFiltration M k).mono (Nat.zero_le (childIndex k j i)) _ hA
    rw [← setIntegral_condExp ((childFiltration M k).le _) (hI i) ha,
      integral_congr_ae (ae_restrict_of_ae (condExp_innovation S k j i hf))]
    simp
  have hb : Integrable (batchInnovation S k j f) (runLaw M k) :=
    integrable_finsetSum _ fun i _ => hI i
  rw [← integral_sub (integrable_centered S k _ hf).integrableOn
    (integrable_centered S k _ hf).integrableOn]
  simp_rw [centeredRecord_increment]
  rw [integral_add (hb.div_const _).integrableOn (hi.const_mul _).integrableOn,
    integral_const_mul, integral_div]
  unfold batchInnovation
  rw [integral_finsetSum _ fun i _ => (hI i).integrableOn]
  simp [hz]

/-- The negative part can lose at most a term linear in elapsed time,
uniformly over deterministic unit-bounded tests, including triangular arrays. -/
theorem mean_bounds (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) (hrev : S.Reversible) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n j, time (K n) j ≤ 1 → ∀ {f : Point d → ℝ},
      Measurable f → (∀ x, |f x| ≤ 1) →
      |∫ ω, centeredRecord S (K n) ω j f ∂runLaw M (K n)| ≤ L * time (K n) j ∧
      (∫ ω, max (-centeredRecord S (K n) ω 0 f) 0 ∂runLaw M (K n)) - L * time (K n) j ≤
        ∫ ω, max (-centeredRecord S (K n) ω j f) 0 ∂runLaw M (K n) := by
  obtain ⟨L,hL,h⟩ := drift_moment S K hp hrev zero_le_one
  refine ⟨L,hL,?_⟩
  intro n j hj f hf bf
  let k := K n
  let P := runLaw M k
  let X l (ω : Noise M k) := centeredRecord S k ω l f
  have hbb : BB f := ⟨hf,1,bf⟩
  have hi (l) : Integrable (X l) P := integrable_centered S k l hbb
  have aux (A : Set (Noise M k)) (hA : MeasurableSet[childFiltration M k 0] A) :
      |(∫ ω in A, X j ω ∂P) - ∫ ω in A, X 0 ω ∂P| ≤ L * time k j := by
    induction j with
    | zero => simp [time]
    | succ j ih =>
      have hj' := (time_mono k (Nat.le_succ j)).trans hj
      obtain ⟨hm,hl⟩ := h n j hj' hf bf
      rw [mul_one] at hl
      apply (abs_sub_le _ (∫ ω in A, X j ω ∂P) _).trans
      have he := mean_step S k j hbb (hm.integrable (by norm_num)) hA
      change (∫ ω in A, X (j+1) ω ∂P) - (∫ ω in A, X j ω ∂P) = _ at he
      rw [he, abs_mul, abs_of_pos (fraction_pos _), time_succ]
      have hb := (abs_setIntegral_le_two hm A).trans hl
      have hs := mul_le_mul (fraction_le_step k) hb (abs_nonneg _) (step_pos k).le
      linarith only [ih hj',hs]
  constructor
  · have hz : (∫ ω, X 0 ω ∂P) = 0 := by
      unfold X P centeredRecord
      rw [integral_const_mul, integral_sub (integrable_recordMean S k 0 hbb) (integrable_const _),
        integral_recordMean_zero S k hbb]
      simp [center]
    simpa only [Measure.restrict_univ,hz,sub_zero] using aux univ MeasurableSet.univ
  let A := {ω | X 0 ω ≤ 0}
  have hA : MeasurableSet[childFiltration M k 0] A := by
    have h0 : Measurable[childFiltration M k 0] (fun ω : Noise M k => ω.1) :=
      (comap_measurable (childHistory M k (batchIndex k 0) (childSlot k 0))).fst.fst
    have hX : Measurable[childFiltration M k 0] (X 0) := by
      simp only [X,centeredRecord_zero]
      exact (((Finset.measurable_sum _ fun i _ => hf.comp ((measurable_pi_apply i).comp h0)).div_const
        _).sub_const _).const_mul _
    exact measurableSet_le hX measurable_const
  have ha : MeasurableSet A := (childFiltration M k).le 0 _ hA
  have he : (fun ω => max (-X 0 ω) 0) = A.indicator (fun ω => -X 0 ω) := by
    funext ω
    by_cases hw : X 0 ω ≤ 0
    · rw [indicator_of_mem (show ω ∈ A from hw), max_eq_left (neg_nonneg.mpr hw)]
    · rw [indicator_of_notMem (show ω ∉ A from hw), max_eq_right (neg_nonpos.mpr (le_of_not_ge hw))]
  have hb : (∫ ω, A.indicator (fun ω => -X j ω) ω ∂P) ≤
      ∫ ω, max (-X j ω) 0 ∂P := by
    refine integral_mono ((hi j).neg.indicator ha) ((hi j).neg.sup (integrable_const 0)) ?_
    intro ω
    by_cases hw : ω ∈ A
    · exact (indicator_of_mem hw _).trans_le (le_max_left ..)
    · exact (indicator_of_notMem hw _).trans_le (le_max_right ..)
  change (∫ ω, max (-X 0 ω) 0 ∂P) - L * time k j ≤ ∫ ω, max (-X j ω) 0 ∂P
  rw [he,integral_indicator ha, integral_neg]
  rw [integral_indicator ha,integral_neg] at hb
  linarith only [hb,(abs_le.mp (aux A hA)).2]

end ParticleReview.Growing.Wide
