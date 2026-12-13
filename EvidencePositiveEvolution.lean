module

public import EvidenceResponseBounds
public import ComparisonSimplex

/-! # Trace cancellation for tests supported inside the terminal cut (C1, 6–11) -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d : ℕ}

/-- C1 (6). The full replacement kernel followed by the strict physical cut. -/
def positiveGenerator (M : Model d) (u : ℝ) (f : Point d → ℝ) : Point d → ℝ :=
  cutTest M (r u) (replacementTest M (r u) f)

/-- The earliest positive operator acts last, as for `orderedResponse`. -/
def positiveOrderedResponse (M : Model d) {k : ℕ} (u : Fin k → ℝ)
    (f : Point d → ℝ) : Point d → ℝ :=
  (List.finRange k).foldr (fun i h => positiveGenerator M (u i) h) f

def positiveEvolutionTerm (M : Model d) (s t : ℝ) (f : Point d → ℝ) :
    ℕ → Point d → ℝ
  | 0 => f
  | k + 1 => fun x => ∫ u in timeSimplex (k+1) s t, positiveOrderedResponse M u f x

/-- C1 (7). Ordered evolution using just the positive cut-and-kernel operators. -/
def positiveEvolution (M : Model d) (s t : ℝ) (f : Point d → ℝ) (x : Point d) : ℝ :=
  ∑' k, positiveEvolutionTerm M s t f k x

private theorem trace_zero (M : Model d) {a : ℝ} {f : Point d → ℝ}
    (hf : ∀ x, a ≤ M.mass x → f x = 0) : tau M a f = 0 := by
  unfold tau
  have hm : MeasurableSet {x | M.mass x = a} :=
    measurableSet_eq_fun M.measurable_mass measurable_const
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem hm] with x hx
  simp [hf x (le_of_eq (show M.mass x = a from hx).symm)]

private theorem positiveOrderedResponse_cons (M : Model d) {k : ℕ} (v : ℝ)
    (u : Fin k → ℝ) (f : Point d → ℝ) :
    positiveOrderedResponse M (Fin.cons v u) f =
      positiveGenerator M v (positiveOrderedResponse M u f) := by
  simp [positiveOrderedResponse, List.finRange_succ, List.foldr_map]

/-- C1 (9). The strict support of the suffix gives zero physical trace at
the next time. The equalities hold everywhere, including cut surfaces. -/
theorem orderedResponse_eq_positive_of_supported (M : Model d) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) {f : Point d → ℝ} (hf : ∀ x, r t ≤ M.mass x → f x = 0)
    {k : ℕ} {u : Fin k → ℝ} (hu : u ∈ timeSimplex k s t) :
    orderedResponse M u f = positiveOrderedResponse M u f ∧
      ∀ x, r s ≤ M.mass x → positiveOrderedResponse M u f x = 0 := by
  induction k generalizing s with
  | zero =>
    exact ⟨rfl, fun x hx => hf x ((Real.exp_le_exp.mpr (neg_le_neg hst)).trans hx)⟩
  | succ k ih =>
    have h₀ := hu.2 0
    have ht : Fin.tail u ∈ timeSimplex k (u 0) t := by
      refine ⟨hu.1.comp Fin.strictMono_succ, fun i => ?_⟩
      exact ⟨hu.1 (Fin.succ_pos i), (hu.2 i.succ).2⟩
    obtain ⟨he,hz⟩ := ih (hs.trans h₀.1.le) h₀.2.le ht
    have hτ := trace_zero M hz
    have hp := hs.trans_lt h₀.1
    rw [← Fin.cons_self_tail u, orderedResponse_cons, positiveOrderedResponse_cons, he]
    constructor
    · simp [backwardGenerator, hp.ne', hτ, positiveGenerator]
    · intro x hx
      have hle : r (u 0) ≤ M.mass x :=
        (Real.exp_le_exp.mpr (neg_le_neg h₀.1.le)).trans hx
      simp [positiveGenerator, cutTest, not_lt.mpr hle]

/-- Termwise equality and preservation of support in C1 (10). -/
theorem backwardTerm_eq_positive_of_supported (M : Model d) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) {f : Point d → ℝ} (hf : ∀ x, r t ≤ M.mass x → f x = 0)
    (k : ℕ) (x : Point d) :
    backwardTerm M t f k s x = positiveEvolutionTerm M s t f k x ∧
      (r s ≤ M.mass x → positiveEvolutionTerm M s t f k x = 0) := by
  cases k with
  | zero => exact ⟨rfl, fun hx => hf x ((Real.exp_le_exp.mpr (neg_le_neg hst)).trans hx)⟩
  | succ k =>
    constructor
    · apply setIntegral_congr_fun (measurableSet_timeSimplex _ _ _)
      exact fun u hu => congrFun (orderedResponse_eq_positive_of_supported M hs hst hf hu).1 x
    · intro hx
      unfold positiveEvolutionTerm
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (measurableSet_timeSimplex _ _ _)] with u hu
      exact (orderedResponse_eq_positive_of_supported M hs hst hf hu).2 x hx

/-- C1 (10), for any terminal test vanishing on and outside its cut. -/
theorem backward_eq_positiveEvolution (M : Model d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {f : Point d → ℝ} (hf : ∀ x, r t ≤ M.mass x → f x = 0) :
    backward M s t f = positiveEvolution M s t f := by
  funext x
  exact tsum_congr fun k => (backwardTerm_eq_positive_of_supported M hs hst hf k x).1

theorem positiveEvolution_eq_zero_of_mass_ge (M : Model d) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) {f : Point d → ℝ} (hf : ∀ x, r t ≤ M.mass x → f x = 0)
    {x : Point d} (hx : r s ≤ M.mass x) : positiveEvolution M s t f x = 0 := by
  simp only [positiveEvolution, fun k => (backwardTerm_eq_positive_of_supported M hs hst hf k x).2 hx,
    tsum_zero]

theorem tau_positiveEvolution_eq_zero (M : Model d) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) {f : Point d → ℝ} (hf : ∀ x, r t ≤ M.mass x → f x = 0) :
    tau M (r s) (positiveEvolution M s t f) = 0 :=
  trace_zero M fun _ hx => positiveEvolution_eq_zero_of_mass_ge M hs.le hst hf hx

private theorem forcing_support (M : Model d) (t : ℝ) (x : Point d) (hx : r t ≤ M.mass x) :
    evidenceForcing M t x = 0 := by
  simp [evidenceForcing, cutTest, not_lt.mpr hx]

theorem backward_evidenceForcing_eq_positiveEvolution (M : Model d) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    backward M s t (evidenceForcing M t) = positiveEvolution M s t (evidenceForcing M t) :=
  backward_eq_positiveEvolution M hs hst (forcing_support M t)

/-- C1 (11–12), with the deterministic factor outside the evolution. -/
theorem evidenceResponse_eq_positiveEvolution (M : Model d) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (x : Point d) :
    evidenceResponse M s t x = r s * M.likelihood x +
      ∫ u in s..t, r u * positiveEvolution M s u (evidenceForcing M u) x := by
  unfold evidenceResponse
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le hst
  intro u hu
  simp only [backward_evidenceForcing_eq_positiveEvolution M hs hu.1.le]

theorem evidenceResponse_eq_of_mass_ge (M : Model d) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) {x : Point d} (hx : r s ≤ M.mass x) :
    evidenceResponse M s t x = r s * M.likelihood x := by
  rw [evidenceResponse_eq_positiveEvolution M hs hst, intervalIntegral.integral_of_le hst]
  suffices (∫ u in Ioc s t, r u * positiveEvolution M s u (evidenceForcing M u) x) = 0 by
    rw [this, add_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [positiveEvolution_eq_zero_of_mass_ge M hs hu.1.le (forcing_support M u) hx, mul_zero]
  rfl

private theorem abs_positiveOrderedResponse_le (M : Model d) {f : Point d → ℝ}
    {C : ℝ} (hf : ∀ x, |f x| ≤ C) {k : ℕ} (u : Fin k → ℝ) (x : Point d) :
    |positiveOrderedResponse M u f x| ≤ C := by
  induction k generalizing x with
  | zero => exact hf x
  | succ k ih =>
    rw [← Fin.cons_self_tail u, positiveOrderedResponse_cons, positiveGenerator, cutTest]
    split
    · exact abs_iterate_attemptTest_le M _ M.T (ih (Fin.tail u)) x
    · simpa using (abs_nonneg _).trans (hf x)

/-- No factor of two is needed at any depth of the positive evolution. -/
theorem abs_positiveEvolutionTerm_le (M : Model d) {s t : ℝ} (hst : s ≤ t)
    {f : Point d → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) (k : ℕ) (x : Point d) :
    |positiveEvolutionTerm M s t f k x| ≤ C * ((t - s) ^ k / k.factorial) := by
  cases k with
  | zero => simpa [positiveEvolutionTerm] using hf x
  | succ k =>
    have hC := (abs_nonneg (f x)).trans (hf x)
    have h := norm_setIntegral_le_of_norm_le_const
      (f := fun u => positiveOrderedResponse M u f x) (C := C)
      (timeSimplex_volume_lt_top (k+1) s t) (fun u _ => abs_positiveOrderedResponse_le M hf u x)
    exact h.trans (mul_le_mul_of_nonneg_left (timeSimplex_real_volume_le (k+1) hst) hC)

/-- C1 (8), including bounded tests without a terminal support restriction. -/
theorem abs_positiveEvolution_le_exp (M : Model d) {s t : ℝ} (hst : s ≤ t)
    {f : Point d → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) (x : Point d) :
    |positiveEvolution M s t f x| ≤ C * Real.exp (t - s) := by
  have hsum := (Real.summable_pow_div_factorial (t-s)).mul_left C
  apply (tsum_of_norm_bounded (f := fun k => positiveEvolutionTerm M s t f k x)
    hsum.hasSum (fun k => abs_positiveEvolutionTerm_le M hst hf k x)).trans_eq
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

theorem abs_evidenceForcing_le_one (M : Model d) (u : ℝ) (x : Point d) :
    |evidenceForcing M u x| ≤ 1 := by
  have hpos (n : ℕ) : 0 ≤ (attemptTest M (r u))^[n] M.likelihood := by
    induction n with
    | zero => exact fun y => (M.likelihood_pos y).le
    | succ n ih => simpa only [Function.iterate_succ_apply'] using attemptTest_nonneg M (r u) ih
  have hP : 0 ≤ replacementTest M (r u) M.likelihood x := hpos M.T x
  have hQ : |replacementTest M (r u) M.likelihood x| ≤ 1 :=
    abs_iterate_attemptTest_le M (r u) M.T
      (fun y => (abs_of_pos (M.likelihood_pos y)).trans_le (M.likelihood_le_one y)) x
  rw [abs_of_nonneg hP] at hQ
  unfold evidenceForcing cutTest
  split
  · rw [abs_le]
    constructor <;> linarith [M.likelihood_le_one x, M.likelihood_pos x]
  · norm_num

/-- C1 (15). The positive evolution cancels the exponential time weight. -/
theorem abs_evidenceResponse_sub_le_sharp (M : Model d) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (x : Point d) :
    |evidenceResponse M s t x - r s * M.likelihood x| ≤ r s * (t-s) := by
  rw [evidenceResponse_eq_positiveEvolution M hs hst, add_sub_cancel_left, ← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := r s) ?_).trans_eq
  · simp [abs_of_nonneg (sub_nonneg.mpr hst), mul_comm]
  intro u hu
  rw [uIoc_of_le hst] at hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < r u from Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left
    (abs_positiveEvolution_le_exp M hu.1.le (abs_evidenceForcing_le_one M u) x)
    (show 0 ≤ r u from (Real.exp_pos _).le)).trans_eq
  rw [one_mul, r, r, ← Real.exp_add]
  congr 1
  ring

open Filter
open scoped Topology

/-- C1 (75). As the birth time approaches the terminal time, the evidence
weight tends uniformly over the entire physical space to the weighted likelihood. -/
theorem tendstoUniformly_evidenceResponse_terminal (M : Model d) {t : ℝ} (ht : 0 < t) :
    TendstoUniformly (fun s => evidenceResponse M s t) (fun x => r t * M.likelihood x)
      (𝓝[<] t) := by
  have hnear : ∀ᶠ s in 𝓝[<] t, 0 < s ∧ s < t :=
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds ht)).and self_mem_nhdsWithin
  have hr : Continuous r := Real.continuous_exp.comp continuous_neg
  have he : Tendsto (fun s => r s * (t - s) + |r s - r t|) (𝓝[<] t) (𝓝 0) := by
    have hc : Continuous (fun s => r s * (t - s) + |r s - r t|) := by fun_prop
    simpa using (hc.continuousAt (x := t)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio t))
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [hnear, he.eventually (gt_mem_nhds hε)] with s hs hεs x
  rw [dist_comm]
  apply (dist_triangle _ (r s * M.likelihood x) _).trans_lt
  apply lt_of_le_of_lt _ hεs
  rw [Real.dist_eq, Real.dist_eq, ← sub_mul, abs_mul]
  exact add_le_add (abs_evidenceResponse_sub_le_sharp M hs.1.le hs.2.le x)
    (mul_le_of_le_one_right (abs_nonneg _)
      ((abs_of_pos (M.likelihood_pos x)).trans_le (M.likelihood_le_one x)))

end NestedSampling
