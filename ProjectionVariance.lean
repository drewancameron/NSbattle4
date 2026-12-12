module

public import XiCovariance
public import InitialObservationCLT
public import ShellChartGluing
public import EvidenceCovarianceRegular
public import IntegratedCovariance

/-! # Nonnegative variances of the projected field (G5.58 and G5.60) -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace NestedSampling
variable {d m n : ℕ}

private theorem cutTest_regular (M : Model d) (a : ℝ) {f : Point d → ℝ} (hf : Measurable f)
    (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Measurable (cutTest M a f) ∧ ∃ B : ℝ, ∀ x, |cutTest M a f x| ≤ B := by
  obtain ⟨C, hC⟩ := bf
  refine ⟨Measurable.ite (measurableSet_lt M.measurable_mass measurable_const) hf measurable_const,
    C, fun x => ?_⟩
  unfold cutTest
  split
  · exact hC x
  · simpa using (abs_nonneg _).trans (hC x)

/-- Any single bounded Borel field coordinate has nonnegative variance. -/
theorem xiCov_self_nonneg (M : Model d) {t : ℝ} (ht : 0 ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    0 ≤ xiCov M t f t f := by
  obtain ⟨p, hp⟩ := M.minimum_zero
  simpa using xiCov_positive_semidefinite M hp (fun a g _ _ => M.tau_eq_massAngularTrace hp a g)
    (H := t) 1 (fun _ => ⟨t, ht, le_rfl⟩) (fun _ => f) (fun _ => 1)
    (fun _ => hf) (fun _ => bf)

/-- The live projection at positive time uses two correlated field tests, with the
physical surface trace multiplying the second test. At zero it uses the uncut test. -/
theorem liveProjection_variance_nonneg (M : Model d) {t : ℝ} (ht : 0 ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    0 ≤ liveProjection M (fun u g => liveProjection M (xiCov M u g) t f) t f := by
  by_cases h : t = 0
  · simpa [liveProjection, h] using xiCov_self_nonneg M ht hf bf
  obtain ⟨p, hp⟩ := M.minimum_zero
  let g := cutTest M (r t) f
  let b := cutTest M (r t) (fun _ => 1)
  let a := tau M (r t) f
  obtain ⟨hg, bg⟩ := cutTest_regular M (r t) hf bf
  obtain ⟨hb, bb⟩ := cutTest_regular M (r t) (f := fun _ => 1) measurable_const
    ⟨1, fun _ => by simp⟩
  have hq := xiCov_positive_semidefinite M hp (fun s u _ _ => M.tau_eq_massAngularTrace hp s u)
    (H := t) 2 (fun _ => ⟨t, ht, le_rfl⟩) ![g, b] ![1, -a]
    (by intro i; fin_cases i; exact hg; exact hb)
    (by intro i; fin_cases i; exact bg; exact bb)
  refine hq.trans_eq ?_
  simp [Fin.sum_univ_two, liveProjection, h, g, b, a]
  ring

/-- All coordinates except the integrated evidence, including both clocks
and both mass cutoffs. No regularity of the evidence integrals is needed. -/
theorem limitCov_self_nonneg_of_ne_evidence (M : Model d) (F : Tests M m n)
    {t : ℝ} (ht : 0 ≤ t) (c : Coord m n) (hc : c ≠ .evidence) :
    0 ≤ limitCov M F t c t c := by
  obtain ⟨hb, bb⟩ := cutTest_regular M (r t) (f := fun _ => 1) measurable_const
    ⟨1, fun _ => by simp⟩
  have hclock := xiCov_self_nonneg M ht hb bb
  have hmass := mul_nonneg (sq_nonneg (-(r t))) hclock
  rw [sq, mul_assoc] at hmass
  cases c with
  | record i =>
    obtain ⟨hf, bf⟩ := F.record_measurable_bounded i
    exact xiCov_self_nonneg M ht hf bf
  | cut i =>
    obtain ⟨hf, bf⟩ := cutTest_regular M (r t) (F.continuous_base i).measurable (F.bounded_base i)
    exact xiCov_self_nonneg M ht hf bf
  | current | revealed => exact hmass
  | currentClock | revealedClock => exact hclock
  | live i => exact liveProjection_variance_nonneg M ht (F.continuous_base i).measurable (F.bounded_base i)
  | evidence => exact (hc rfl).elim

namespace EvidenceVariance

/-- Extend times outside the integration interval by the positive terminal time. -/
private def clock (t s : ℝ) := if s ∈ Ioo 0 t then s else t

private theorem clock_mem {t : ℝ} (ht : 0 < t) (s : ℝ) : clock t s ∈ Ioc 0 t := by
  unfold clock
  split
  · exact ⟨‹s ∈ Ioo 0 t›.1, ‹s ∈ Ioo 0 t›.2.le⟩
  · exact ⟨ht, le_rfl⟩

private def weight (M : Model d) (t s : ℝ) : Fin 4 → ℝ :=
  ![r t / t, r (clock t s), -r (clock t s),
    r (clock t s) * tau M (r (clock t s)) M.likelihood]

private def time (t s : ℝ) : Fin 4 → ℝ :=
  ![t, clock t s, clock t s, clock t s]

private def test (M : Model d) (t s : ℝ) : Fin 4 → Point d → ℝ :=
  ![M.likelihood, M.likelihood, cutTest M (r (clock t s)) M.likelihood,
    cutTest M (r (clock t s)) (fun _ => 1)]

private def field (M : Model d) (t s : ℝ) (X : ℝ → (Point d → ℝ) → ℝ) :=
  ∑ i, weight M t s i * X (time t s i) (test M t s i)

private def pair (M : Model d) (t s u : ℝ) :=
  field M t s (fun v f => field M t u (xiCov M v f))

private theorem regular (M : Model d) (F : Tests M m n) (t s : ℝ) (i : Fin 4) :
    Measurable (test M t s i) ∧ ∃ C, ∀ x, |test M t s i x| ≤ C := by
  have hl := (F.continuous_base F.likelihoodIndex).measurable
  have bl := F.bounded_base F.likelihoodIndex
  rw [F.likelihood_eq] at hl bl
  fin_cases i
  · exact ⟨hl, bl⟩
  · exact ⟨hl, bl⟩
  · exact cutTest_regular M _ hl bl
  · exact cutTest_regular M _ (f := fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩

private theorem time_mem {t : ℝ} (ht : 0 < t) (s : ℝ) (i : Fin 4) :
    time t s i ∈ Icc 0 t := by
  have h := clock_mem ht s
  fin_cases i
  · exact ⟨ht.le, le_rfl⟩
  all_goals exact ⟨h.1.le, h.2⟩

private theorem pair_psd (M : Model d) (F : Tests M m n) {t : ℝ} (ht : 0 < t)
    (k : ℕ) (x : Fin k → ℝ) (a : Fin k → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * pair M t (x i) (x j) := by
  obtain ⟨p, hp⟩ := M.minimum_zero
  let e := (Fintype.equivFin (Fin k × Fin 4)).symm
  let T (i : Fin k × Fin 4) : Icc 0 t := ⟨_, time_mem ht (x i.1) i.2⟩
  let f (i : Fin k × Fin 4) := test M t (x i.1) i.2
  let b (i : Fin k × Fin 4) := a i.1 * weight M t (x i.1) i.2
  have hq : 0 ≤ ∑ i, ∑ j, b i * b j * xiCov M (T i) (f i) (T j) (f j) := by
    rw [← Equiv.sum_comp e]
    simp_rw [← Equiv.sum_comp e (fun j => b _ * b j * xiCov M _ _ (T j) (f j))]
    exact xiCov_positive_semidefinite M hp (fun s u _ _ => M.tau_eq_massAngularTrace hp s u)
      _ (T ∘ e) (f ∘ e) (b ∘ e) (fun i => (regular M F _ _ _).1) (fun i => (regular M F _ _ _).2)
  refine hq.trans_eq ?_
  simp only [Fintype.sum_prod_type, pair, field, b, T, f, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

private theorem integral_field (M : Model d) (F : Tests M m n) {t : ℝ} (ht : 0 < t)
    (X : ℝ → (Point d → ℝ) → ℝ) (hX : IntegrableOn (evidenceIntegrand M X) (Ioo 0 t)) :
    (∫ s in Ioo 0 t, field M t s X) = projectField M F X t .evidence := by
  have he (s : ℝ) (hs : s ∈ Ioo 0 t) :
      field M t s X = r t / t * X t M.likelihood + evidenceIntegrand M X s := by
    simp [field, weight, time, test, clock, hs, evidenceIntegrand, liveProjection, hs.1.ne',
      Fin.sum_univ_succ]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo he, integral_add (integrable_const _) hX,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, sub_zero, max_eq_left ht.le,
    projectField]
  field_simp

open EvidenceBounds

private theorem bb_sum {A : Type*} [MeasurableSpace A] {f : Fin 4 → A → ℝ}
    (hf : ∀ i, BB (f i)) : BB (fun x => ∑ i, f i x) := by
  simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] using
    (hf 0).add ((hf (Fin.succ 0)).add ((hf (Fin.succ 0).succ).add (hf (Fin.succ 0).succ.succ)))

private theorem clock_meas (t : ℝ) : Measurable (clock t) :=
  measurable_id.ite measurableSet_Ioo measurable_const

private theorem weight_bb (M : Model d) {t : ℝ} (ht : 0 < t) (i : Fin 4) :
    BB (fun s => weight M t s i) := by
  obtain ⟨p, hp⟩ := M.minimum_zero
  have hr : BB (fun s => r (clock t s)) := by
    refine ⟨Real.measurable_exp.comp (clock_meas t).neg, 1, fun s => ?_⟩
    rw [r, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (clock_mem ht s).1.le)
  fin_cases i
  · exact BB.const _
  · exact hr
  · simpa [weight] using (BB.const 0).sub hr
  · exact hr.mul (trace M hp (fun a g _ _ => M.tau_eq_massAngularTrace hp a g)
      (clock_meas t) (fun s => (clock_mem ht s).1))

private theorem time_meas (t : ℝ) (i : Fin 4) : Measurable (fun s => time t s i) := by
  fin_cases i
  · exact measurable_const
  all_goals exact clock_meas t

private theorem test_bb (M : Model d) {A : Type*} [MeasurableSpace A]
    {x : A → ℝ} (hx : Measurable x) (t : ℝ) (i : Fin 4) :
    BB (Function.uncurry fun y => test M t (x y) i) := by
  have hl : BB (fun p : A × Point d => M.likelihood p.2) := (likelihood M).comp measurable_snd
  fin_cases i
  · exact hl
  · exact hl
  · exact hl.cut M ((clock_meas t).comp hx)
  · exact (BB.const 1).cut M ((clock_meas t).comp hx)

private theorem entry_bb (M : Model d) {t : ℝ} (ht : 0 < t) (i j : Fin 4) :
    BB (fun y : ℝ × ℝ =>
      xiCov M (time t y.1 i) (test M t y.1 i) (time t y.2 j) (test M t y.2 j)) := by
  obtain ⟨p, hp⟩ := M.minimum_zero
  exact kernel M hp (fun a g _ _ => M.tau_eq_massAngularTrace hp a g)
    (A := ℝ × ℝ) (t := fun y => time t y.1 i) (v := fun y => time t y.2 j)
    ((time_meas t i).comp measurable_fst) ((time_meas t j).comp measurable_snd)
    (H := t) (fun y => (time_mem ht y.1 i).2) (fun y => (time_mem ht y.2 j).2)
    (f := fun y => test M t y.1 i) (g := fun y => test M t y.2 j)
    (test_bb M measurable_fst t i) (test_bb M measurable_snd t j)

private theorem pair_bb (M : Model d) {t : ℝ} (ht : 0 < t) :
    BB (Function.uncurry (pair M t)) := by
  let h := fun i j (y : ℝ × ℝ) =>
    xiCov M (time t y.1 i) (test M t y.1 i) (time t y.2 j) (test M t y.2 j)
  let k := fun i j (y : ℝ × ℝ) => weight M t y.2 j * h i j y
  have hk (i j) : BB (k i j) :=
    ((weight_bb M ht j).comp (measurable_snd (α := ℝ))).mul (entry_bb M ht i j)
  let l := fun i (y : ℝ × ℝ) => weight M t y.1 i * ∑ j, k i j y
  have hl (i) : BB (l i) :=
    ((weight_bb M ht i).comp (measurable_fst (β := ℝ))).mul (bb_sum (f := k i) (hk i))
  exact bb_sum (f := l) hl

private theorem integral_pair (M : Model d) (F : Tests M m n) {t : ℝ} (ht : 0 < t)
    (hin : ∀ v ∈ Icc 0 t, ∀ f : Point d → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
      IntegrableOn (evidenceIntegrand M (xiCov M v f)) (Ioo 0 t))
    (hout : IntegrableOn (evidenceIntegrand M
      (fun v f => projectField M F (xiCov M v f) t .evidence)) (Ioo 0 t)) :
    (∫ s in Ioo 0 t, ∫ u in Ioo 0 t, pair M t s u) =
      limitCov M F t .evidence t .evidence := by
  unfold limitCov
  rw [← integral_field M F ht _ hout]
  apply integral_congr_ae
  apply ae_of_all
  intro s
  have hi (i : Fin 4) := hin _ (time_mem ht s i) _ (regular M F t s i).1 (regular M F t s i).2
  have hf (i : Fin 4) :
      IntegrableOn (fun u => field M t u (xiCov M (time t s i) (test M t s i))) (Ioo 0 t) := by
    let X := xiCov M (time t s i) (test M t s i)
    apply ((integrable_const (r t / t * X t M.likelihood)).add (hi i)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    simp [X, field, weight, time, test, clock, hu, evidenceIntegrand, liveProjection, hu.1.ne',
      Fin.sum_univ_succ]
    ring
  unfold pair
  change (∫ u in Ioo 0 t, ∑ i, weight M t s i * field M t u
    (xiCov M (time t s i) (test M t s i))) = _
  rw [integral_finsetSum _ (fun i _ => (hf i).const_mul _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, integral_field M F ht _ (hi i)]

/-- The weighted evidence covariance is a double integral of a positive
semidefinite kernel. The terminal evaluation is spread over the interval as
a constant, giving the same factor r(t) after integration. -/
theorem evidence_nonneg (M : Model d) (F : Tests M m n) {t : ℝ} (ht : 0 < t)
    (hin : ∀ v ∈ Icc 0 t, ∀ f : Point d → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
      IntegrableOn (evidenceIntegrand M (xiCov M v f)) (Ioo 0 t))
    (hout : IntegrableOn (evidenceIntegrand M
      (fun v f => projectField M F (xiCov M v f) t .evidence)) (Ioo 0 t)) :
    0 ≤ limitCov M F t .evidence t .evidence := by
  rw [← integral_pair M F ht hin hout]
  have hb := pair_bb M ht
  obtain ⟨C, hC⟩ := hb.bound
  exact integral_integral_nonneg_of_psd hb.meas ⟨C, fun s u => hC (s, u)⟩ (pair_psd M F ht)

end EvidenceVariance

/-- All projected variances in covarianceRegular, including integrated
evidence, are nonnegative at every nonnegative time. -/
theorem limitCov_self_nonneg (M : Model d) (F : Tests M m n)
    {t : ℝ} (ht : 0 ≤ t) (c : Coord m n) :
    0 ≤ limitCov M F t c t c := by
  by_cases h : c = .evidence
  · subst c
    rcases ht.eq_or_lt with he | ht'
    · subst t
      have hl := (F.continuous_base F.likelihoodIndex).measurable
      have bl := F.bounded_base F.likelihoodIndex
      rw [F.likelihood_eq] at hl bl
      simpa [limitCov, projectField, r] using xiCov_self_nonneg M le_rfl hl bl
    obtain ⟨p, hp⟩ := M.minimum_zero
    have hτ := fun (a : Ioo (0 : ℝ) 1) (g : Point d → ℝ) (_ : Measurable g)
      (_ : ∃ B : ℝ, ∀ x, |g x| ≤ B) => M.tau_eq_massAngularTrace hp a g
    exact EvidenceVariance.evidence_nonneg M F ht'
      (fun v _ _ hf bf => EvidenceBounds.inner_evidence M hp hτ v t hf bf)
      (EvidenceBounds.outer_evidence M hp hτ F t t .evidence)
  · exact limitCov_self_nonneg_of_ne_evidence M F ht c h

end NestedSampling
