module

public import RefreshProjection
public import RefreshXiCovariance
import all EvidenceCovarianceRegular
import all ProjectionVariance
import SurfaceFiniteness

/-! # Covariance regularity for ordered Markov refreshment

The seven fields retain the physical shell measure, both evidence integrals
and the full projected variance. For positive time the evidence variance is
a double integral of a positive semidefinite kernel (G5.58–60). -/

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory
namespace NestedSampling
variable {d m n : ℕ}

structure refreshCovarianceRegular (M : Model d) (Rs : List (Kernel (Point d) (Point d))) (F : RefreshTests M Rs m n) (H : ℝ) : Prop where
  surface : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ f : Point d → ℝ,
    Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    IntegrableOn (fun x => f x * (M.p x / ‖gradient M.mass x‖)) {x | M.mass x = a}
      (Measure.euclideanHausdorffMeasure (d - 1))
  surface_unit : ∀ a ∈ Set.Ioo (0 : ℝ) 1, tau M a (fun _ => 1) = 1
  birth : ∀ t ∈ Set.Icc (0 : ℝ) H, ∀ v ∈ Set.Icc (0 : ℝ) H,
    ∀ f g : Point d → ℝ, Measurable f → Measurable g →
    (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
    IntegrableOn (fun s => testCov (fluidLiveMean M s) (refreshBackward M Rs s t f) (refreshBackward M Rs s v g))
      (Set.Ioo 0 (min t v))
  xi_positive_semidefinite : ∀ (k : ℕ) (t : Fin k → Set.Icc (0 : ℝ) H)
      (f : Fin k → Point d → ℝ) (a : Fin k → ℝ),
    (∀ i, Measurable (f i)) → (∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C) →
    0 ≤ ∑ i, ∑ j, a i * a j * refreshXiCov M Rs (t i) (f i) (t j) (f j)
  inner_evidence : ∀ t ∈ Set.Icc (0 : ℝ) H, ∀ v ∈ Set.Icc (0 : ℝ) H,
    ∀ f : Point d → ℝ, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    IntegrableOn (evidenceIntegrand M (refreshXiCov M Rs t f)) (Set.Ioo 0 v)
  outer_evidence : ∀ t ∈ Set.Icc (0 : ℝ) H, ∀ v ∈ Set.Icc (0 : ℝ) H,
    ∀ c : Coord m n, IntegrableOn (evidenceIntegrand M
      (fun u f => refreshProjectField M Rs F (refreshXiCov M Rs u f) v c)) (Set.Ioo 0 t)
  variance_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) H, ∀ c, 0 ≤ refreshLimitCov M Rs F t c t c

variable (M : Model d) (Rs : List (Kernel (Point d) (Point d)))
    (hRs : ∀ R ∈ Rs, IsMarkovKernel R)
include hRs

namespace EvidenceBounds
variable {A : Type*} [MeasurableSpace A]

/-- The inner evidence field of covarianceRegular, for every bounded Borel
first argument, including fixed tests with jumps. -/
theorem refresh_inner_evidence (t v : ℝ) {f : Point d → ℝ} (hf : Measurable f)
    (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    IntegrableOn (evidenceIntegrand M (refreshXiCov M Rs t f)) (Ioo 0 v) := by
  obtain ⟨m,hm⟩ := M.minimum_zero
  apply integrable_time
  apply integrand M hm (fun a g _ _ => M.tau_eq_massAngularTrace hm a g) (time_meas v) (time_pos v) (fun _ => refreshXiCov M Rs t f)
  intro g hg
  exact refreshKernel M Rs hRs (t := fun _ => t) measurable_const (time_meas v)
    (fun _ => le_max_left t (max v 1)) (fun s => le_max_of_le_right (time_le v s))
    (f := fun _ => f) ((show BB f from ⟨hf,bf⟩).comp measurable_snd) hg


private theorem refresh_project {k l : ℕ} (F : RefreshTests M Rs k l) {t : A → ℝ}
    (ht : Measurable t) {H : ℝ} (htH : ∀ y, t y ≤ H)
    {f : A → Point d → ℝ} (hf : BB (Function.uncurry f)) (v : ℝ) (c : Coord k l) :
    BB (fun y => refreshProjectField M Rs F (refreshXiCov M Rs (t y) (f y)) v c) := by
  have fix (u : ℝ) (g : Point d → ℝ) (hg : BB g) :
      BB (fun y => refreshXiCov M Rs (t y) (f y) u g) :=
    refreshKernel M Rs hRs ht (v := fun _ => u) measurable_const
      (fun y => (htH y).trans (le_max_left _ u)) (fun _ => le_max_right _ _)
      hf (g := fun _ => g) (hg.comp measurable_snd)
  have cut (g : Point d → ℝ) (hg : BB g) : BB (cutTest M (r v) g) :=
    hg.mask (measurableSet_lt M.measurable_mass measurable_const)
  have base (i : Fin l) : BB (F.base i) := ⟨(F.continuous_base i).measurable, F.bounded_base i⟩
  have hone := fix v _ (cut _ (BB.const 1))
  cases c with
  | record i =>
    have h := F.record_measurable_bound hRs i
    exact fix v _ ⟨h.1,h.2⟩
  | cut i => exact fix v _ (cut _ (base i))
  | current | revealed => exact (BB.const _).mul hone
  | currentClock | revealedClock => exact hone
  | live i =>
    by_cases h : v = 0
    · simp only [refreshProjectField, liveProjection, h, ite_true]
      exact fix 0 _ (base i)
    · simp only [refreshProjectField, liveProjection, h, ite_false]
      exact (fix v _ (cut _ (base i))).sub ((BB.const _).mul hone)
  | evidence =>
    simp only [refreshProjectField]
    refine ((BB.const _).mul (fix v _ (likelihood M))).add ?_
    let X (p : A × ℝ) := refreshXiCov M Rs (t p.1) (f p.1)
    obtain ⟨m,hm⟩ := M.minimum_zero
    have hi := integrand M hm (fun a g _ _ => M.tau_eq_massAngularTrace hm a g) ((time_meas v).comp measurable_snd)
      (fun p : A × ℝ => time_pos v p.2) X (fun g hg =>
        refreshKernel M Rs hRs (ht.comp measurable_fst) ((time_meas v).comp measurable_snd)
          (fun p => (htH p.1).trans (le_max_left _ (max v 1)))
          (fun p => le_max_of_le_right (time_le v p.2))
          (f := fun p => f p.1)
          (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) hg)
    have : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) v)) := by
      constructor
      simp [Real.volume_Ioo]
    convert hi.integral (volume.restrict (Ioo (0:ℝ) v)) using 1
    funext y
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    simp [X, time, hs]

/-- The outer evidence field of covarianceRegular, including the double
integral against the second evidence projection in G5.60. -/
theorem refresh_outer_evidence {k l : ℕ} (F : RefreshTests M Rs k l) (t v : ℝ) (c : Coord k l) :
    IntegrableOn (evidenceIntegrand M (fun u f => refreshProjectField M Rs F (refreshXiCov M Rs u f) v c))
      (Ioo 0 t) := by
  obtain ⟨m,hm⟩ := M.minimum_zero
  apply integrable_time
  apply integrand M hm (fun a g _ _ => M.tau_eq_massAngularTrace hm a g) (time_meas t) (time_pos t)
    (fun _ u f => refreshProjectField M Rs F (refreshXiCov M Rs u f) v c)
  exact fun _ hf => refresh_project M Rs hRs F (time_meas t) (time_le t) hf v c

end EvidenceBounds

/-- Any single bounded Borel field coordinate has nonnegative variance. -/
theorem refreshXiCov_self_nonneg {t : ℝ} (ht : 0 ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    0 ≤ refreshXiCov M Rs t f t f := by
  simpa using refreshXiCov_positive_semidefinite M Rs hRs
    (H := t) 1 (fun _ => ⟨t, ht, le_rfl⟩) (fun _ => f) (fun _ => 1)
    (fun _ => hf) (fun _ => bf)

/-- The live projection at positive time uses two correlated field tests, with the
physical surface trace multiplying the second test. At zero it uses the uncut test. -/
theorem refreshLiveProjection_variance_nonneg {t : ℝ} (ht : 0 ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    0 ≤ liveProjection M (fun u g => liveProjection M (refreshXiCov M Rs u g) t f) t f := by
  by_cases h : t = 0
  · simpa [liveProjection, h] using refreshXiCov_self_nonneg M Rs hRs ht hf bf
  let g := cutTest M (r t) f
  let b := cutTest M (r t) (fun _ => 1)
  let a := tau M (r t) f
  obtain ⟨hg, bg⟩ := cutTest_regular M (r t) hf bf
  obtain ⟨hb, bb⟩ := cutTest_regular M (r t) (f := fun _ => 1) measurable_const
    ⟨1, fun _ => by simp⟩
  have hq := refreshXiCov_positive_semidefinite M Rs hRs
    (H := t) 2 (fun _ => ⟨t, ht, le_rfl⟩) ![g, b] ![1, -a]
    (by intro i; fin_cases i; exact hg; exact hb)
    (by intro i; fin_cases i; exact bg; exact bb)
  refine hq.trans_eq ?_
  simp [Fin.sum_univ_two, liveProjection, h, g, b, a]
  ring

/-- All coordinates except the integrated evidence, including both clocks
and both mass cutoffs. No regularity of the evidence integrals is needed. -/
theorem refreshLimitCov_self_nonneg_of_ne_evidence (F : RefreshTests M Rs m n)
    {t : ℝ} (ht : 0 ≤ t) (c : Coord m n) (hc : c ≠ .evidence) :
    0 ≤ refreshLimitCov M Rs F t c t c := by
  obtain ⟨hb, bb⟩ := cutTest_regular M (r t) (f := fun _ => 1) measurable_const
    ⟨1, fun _ => by simp⟩
  have hclock := refreshXiCov_self_nonneg M Rs hRs ht hb bb
  have hmass := mul_nonneg (sq_nonneg (-(r t))) hclock
  rw [sq, mul_assoc] at hmass
  cases c with
  | record i =>
    obtain ⟨hf, bf⟩ := F.record_measurable_bound hRs i
    exact refreshXiCov_self_nonneg M Rs hRs ht hf bf
  | cut i =>
    obtain ⟨hf, bf⟩ := cutTest_regular M (r t) (F.continuous_base i).measurable (F.bounded_base i)
    exact refreshXiCov_self_nonneg M Rs hRs ht hf bf
  | current | revealed => exact hmass
  | currentClock | revealedClock => exact hclock
  | live i => exact refreshLiveProjection_variance_nonneg M Rs hRs ht (F.continuous_base i).measurable (F.bounded_base i)
  | evidence => exact (hc rfl).elim

namespace EvidenceVariance

private def refreshPair (t s u : ℝ) :=
  field M t s (fun v f => field M t u (refreshXiCov M Rs v f))

omit hRs in
private theorem refresh_regular (F : RefreshTests M Rs m n) (t s : ℝ) (i : Fin 4) :
    Measurable (test M t s i) ∧ ∃ C, ∀ x, |test M t s i x| ≤ C := by
  have hl := (F.continuous_base F.likelihoodIndex).measurable
  have bl := F.bounded_base F.likelihoodIndex
  rw [F.likelihood_eq] at hl bl
  fin_cases i
  · exact ⟨hl, bl⟩
  · exact ⟨hl, bl⟩
  · exact cutTest_regular M _ hl bl
  · exact cutTest_regular M _ (f := fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩

private theorem refresh_pair_psd (F : RefreshTests M Rs m n) {t : ℝ} (ht : 0 < t)
    (k : ℕ) (x : Fin k → ℝ) (a : Fin k → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * refreshPair M Rs t (x i) (x j) := by
  let e := (Fintype.equivFin (Fin k × Fin 4)).symm
  let T (i : Fin k × Fin 4) : Icc 0 t := ⟨_, time_mem ht (x i.1) i.2⟩
  let f (i : Fin k × Fin 4) := test M t (x i.1) i.2
  let b (i : Fin k × Fin 4) := a i.1 * weight M t (x i.1) i.2
  have hq : 0 ≤ ∑ i, ∑ j, b i * b j * refreshXiCov M Rs (T i) (f i) (T j) (f j) := by
    rw [← Equiv.sum_comp e]
    simp_rw [← Equiv.sum_comp e (fun j => b _ * b j * refreshXiCov M Rs _ _ (T j) (f j))]
    exact refreshXiCov_positive_semidefinite M Rs hRs
      _ (T ∘ e) (f ∘ e) (b ∘ e) (fun i => (refresh_regular M Rs F _ _ _).1) (fun i => (refresh_regular M Rs F _ _ _).2)
  refine hq.trans_eq ?_
  simp only [Fintype.sum_prod_type, refreshPair, field, b, T, f, Finset.mul_sum]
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


omit hRs in
private theorem refresh_integral_field (F : RefreshTests M Rs m n) {t : ℝ} (ht : 0 < t)
    (X : ℝ → (Point d → ℝ) → ℝ) (hX : IntegrableOn (evidenceIntegrand M X) (Ioo 0 t)) :
    (∫ s in Ioo 0 t, field M t s X) = refreshProjectField M Rs F X t .evidence := by
  have he (s : ℝ) (hs : s ∈ Ioo 0 t) :
      field M t s X = r t / t * X t M.likelihood + evidenceIntegrand M X s := by
    simp [field, weight, time, test, clock, hs, evidenceIntegrand, liveProjection, hs.1.ne',
      Fin.sum_univ_succ]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo he, integral_add (integrable_const _) hX,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, sub_zero, max_eq_left ht.le,
    refreshProjectField]
  field_simp

open EvidenceBounds

private theorem refresh_entry_bb {t : ℝ} (ht : 0 < t) (i j : Fin 4) :
    BB (fun y : ℝ × ℝ =>
      refreshXiCov M Rs (time t y.1 i) (test M t y.1 i) (time t y.2 j) (test M t y.2 j)) := by
  exact refreshKernel M Rs hRs
    (A := ℝ × ℝ) (t := fun y => time t y.1 i) (v := fun y => time t y.2 j)
    ((time_meas t i).comp measurable_fst) ((time_meas t j).comp measurable_snd)
    (H := t) (fun y => (time_mem ht y.1 i).2) (fun y => (time_mem ht y.2 j).2)
    (f := fun y => test M t y.1 i) (g := fun y => test M t y.2 j)
    (test_bb M measurable_fst t i) (test_bb M measurable_snd t j)

private theorem refresh_pair_bb {t : ℝ} (ht : 0 < t) :
    BB (Function.uncurry (refreshPair M Rs t)) := by
  let h := fun i j (y : ℝ × ℝ) =>
    refreshXiCov M Rs (time t y.1 i) (test M t y.1 i) (time t y.2 j) (test M t y.2 j)
  let k := fun i j (y : ℝ × ℝ) => weight M t y.2 j * h i j y
  have hk (i j) : BB (k i j) :=
    ((weight_bb M ht j).comp (measurable_snd (α := ℝ))).mul (refresh_entry_bb M Rs hRs ht i j)
  let l := fun i (y : ℝ × ℝ) => weight M t y.1 i * ∑ j, k i j y
  have hl (i) : BB (l i) :=
    ((weight_bb M ht i).comp (measurable_fst (β := ℝ))).mul (bb_sum (f := k i) (hk i))
  exact bb_sum (f := l) hl


omit hRs in
private theorem refresh_integral_pair (F : RefreshTests M Rs m n) {t : ℝ} (ht : 0 < t)
    (hin : ∀ v ∈ Icc 0 t, ∀ f : Point d → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
      IntegrableOn (evidenceIntegrand M (refreshXiCov M Rs v f)) (Ioo 0 t))
    (hout : IntegrableOn (evidenceIntegrand M
      (fun v f => refreshProjectField M Rs F (refreshXiCov M Rs v f) t .evidence)) (Ioo 0 t)) :
    (∫ s in Ioo 0 t, ∫ u in Ioo 0 t, refreshPair M Rs t s u) =
      refreshLimitCov M Rs F t .evidence t .evidence := by
  unfold refreshLimitCov
  rw [← refresh_integral_field M Rs F ht _ hout]
  apply integral_congr_ae
  apply ae_of_all
  intro s
  have hi (i : Fin 4) := hin _ (time_mem ht s i) _ (refresh_regular M Rs F t s i).1 (refresh_regular M Rs F t s i).2
  have hf (i : Fin 4) :
      IntegrableOn (fun u => field M t u (refreshXiCov M Rs (time t s i) (test M t s i))) (Ioo 0 t) := by
    let X := refreshXiCov M Rs (time t s i) (test M t s i)
    apply ((integrable_const (r t / t * X t M.likelihood)).add (hi i)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    simp [X, field, weight, time, test, clock, hu, evidenceIntegrand, liveProjection, hu.1.ne',
      Fin.sum_univ_succ]
    ring
  unfold refreshPair
  change (∫ u in Ioo 0 t, ∑ i, weight M t s i * field M t u
    (refreshXiCov M Rs (time t s i) (test M t s i))) = _
  rw [integral_finsetSum _ (fun i _ => (hf i).const_mul _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, refresh_integral_field M Rs F ht _ (hi i)]

/-- The weighted evidence covariance is a double integral of a positive
semidefinite kernel. The terminal evaluation is spread over the interval as
a constant, giving the same factor r(t) after integration. -/
theorem refresh_evidence_nonneg (F : RefreshTests M Rs m n) {t : ℝ} (ht : 0 < t)
    (hin : ∀ v ∈ Icc 0 t, ∀ f : Point d → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
      IntegrableOn (evidenceIntegrand M (refreshXiCov M Rs v f)) (Ioo 0 t))
    (hout : IntegrableOn (evidenceIntegrand M
      (fun v f => refreshProjectField M Rs F (refreshXiCov M Rs v f) t .evidence)) (Ioo 0 t)) :
    0 ≤ refreshLimitCov M Rs F t .evidence t .evidence := by
  rw [← refresh_integral_pair M Rs F ht hin hout]
  have hb := refresh_pair_bb M Rs hRs ht
  obtain ⟨C, hC⟩ := hb.bound
  exact integral_integral_nonneg_of_psd hb.meas ⟨C, fun s u => hC (s, u)⟩ (refresh_pair_psd M Rs hRs F ht)

end EvidenceVariance

/-- All projected variances in covarianceRegular, including integrated
evidence, are nonnegative at every nonnegative time. -/
theorem refreshLimitCov_self_nonneg (F : RefreshTests M Rs m n)
    {t : ℝ} (ht : 0 ≤ t) (c : Coord m n) :
    0 ≤ refreshLimitCov M Rs F t c t c := by
  by_cases h : c = .evidence
  · subst c
    rcases ht.eq_or_lt with he | ht'
    · subst t
      have hl := (F.continuous_base F.likelihoodIndex).measurable
      have bl := F.bounded_base F.likelihoodIndex
      rw [F.likelihood_eq] at hl bl
      simpa [refreshLimitCov, refreshProjectField, r] using refreshXiCov_self_nonneg M Rs hRs le_rfl hl bl
    exact EvidenceVariance.refresh_evidence_nonneg M Rs hRs F ht'
      (fun v _ _ hf bf => EvidenceBounds.refresh_inner_evidence M Rs hRs v t hf bf)
      (EvidenceBounds.refresh_outer_evidence M Rs hRs F t t .evidence)
  · exact refreshLimitCov_self_nonneg_of_ne_evidence M Rs hRs F ht c h

/-- All seven regularity fields, with no invariance assumption on the moves. -/
theorem refreshCovarianceRegular_of_model (F : RefreshTests M Rs m n) (H : ℝ) :
    refreshCovarianceRegular M Rs F H := by
  constructor
  · rintro a ha f hf ⟨B,hB⟩
    exact M.integrableOn_massShell ⟨a,ha⟩ hf hB
  · intro a ha
    obtain ⟨z,hz⟩ := M.minimum_zero
    exact (M.tau_eq_massAngularTrace hz ⟨a,ha⟩ _).trans (M.massAngularTrace_one hz _)
  · intro t ht v hv f g hf hg bf bg
    exact refreshBackwardBirthCov_integrableOn M Rs hRs ht.1 hv.1 hf hg bf bg
  · exact refreshXiCov_positive_semidefinite M Rs hRs
  · intro t _ v _ f hf bf
    exact EvidenceBounds.refresh_inner_evidence M Rs hRs t v hf bf
  · intro t _ v _ c
    exact EvidenceBounds.refresh_outer_evidence M Rs hRs F t v c
  · intro t ht c
    exact refreshLimitCov_self_nonneg M Rs hRs F ht.1 c

end NestedSampling
