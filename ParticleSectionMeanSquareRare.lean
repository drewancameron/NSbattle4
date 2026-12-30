module

public import ParticleSectionResponse

/-! # Second moments from a square-integrable majorant off a rare event

A row variable bounded by `C * sqrt N` has vanishing second moment when,
for every small `δ`, it is dominated off an event of probability `o(1/N)`
by a variable with second moment at most `A * δ`. The proof uses the
pathwise majorant `M² + C² N 1_E` on the whole row. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
namespace ParticleReview.Growing

/-- A generic rare-event lemma. The exceptional event may depend on `δ`.
The majorant may depend on the row and need only exist eventually. -/
theorem square_rare {U : ℕ → Type} [∀ n, MeasurableSpace (U n)]
    {P : ∀ n, Measure (U n)} [∀ n, IsProbabilityMeasure (P n)]
    {Y : ∀ n, U n → ℝ} {C A : ℝ}
    (hm : ∀ n, Measurable (Y n))
    (hb : ∀ n x, |Y n x| ≤ C * Real.sqrt (population n))
    (hg : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ E : ∀ n, Set (U n),
      (∀ n, MeasurableSet (E n)) ∧
      Tendsto (fun n => population n * (P n).real (E n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ M : U n → ℝ, MemLp M 2 (P n) ∧
        (∫ x, (M x) ^ 2 ∂P n) ≤ A * δ ∧ ∀ x ∉ E n, |Y n x| ≤ M x) :
    Tendsto (fun n => ∫ x, (Y n x) ^ 2 ∂P n) atTop (𝓝 0) := by
  have hpop : ∀ n, 0 < population n := fun n => by
    unfold population; positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hA1 : 0 < |A| + 1 := by positivity
  set δ : ℝ := min 1 (ε / (2 * (|A| + 1))) with hδdef
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hAδ : A * δ ≤ ε / 2 := by
    have h1 : δ ≤ ε / (2 * (|A| + 1)) := min_le_right _ _
    calc A * δ ≤ |A| * δ := mul_le_mul_of_nonneg_right (le_abs_self A) hδ0.le
      _ ≤ |A| * (ε / (2 * (|A| + 1))) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg A)
      _ = (|A| / (|A| + 1)) * (ε / 2) := by field_simp
      _ ≤ 1 * (ε / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one hA1]
          linarith
      _ = ε / 2 := one_mul _
  obtain ⟨E, hE, hlim, hev⟩ := hg δ hδ0 hδ1
  have hC1 : 0 < C ^ 2 + 1 := by positivity
  have hsmall : ∀ᶠ n in atTop,
      population n * (P n).real (E n) < ε / (2 * (C ^ 2 + 1)) :=
    (tendsto_order.1 hlim).2 _ (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hsmall.and hev)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hs, M, hM, hM2, hYM⟩ := hN n hn
  have hYint : Integrable (fun x => (Y n x) ^ 2) (P n) := by
    refine Integrable.of_bound ((hm n).pow_const 2).aestronglyMeasurable
      ((C * Real.sqrt (population n)) ^ 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb n x) 2
  have hMint : Integrable (fun x => (M x) ^ 2) (P n) := hM.integrable_sq
  have hIint : Integrable
      (fun x => (E n).indicator (fun _ => C ^ 2 * population n) x) (P n) :=
    (integrable_const _).indicator (hE n)
  have hpt : ∀ x, (Y n x) ^ 2 ≤
      (M x) ^ 2 + (E n).indicator (fun _ => C ^ 2 * population n) x := by
    intro x
    by_cases hx : x ∈ E n
    · rw [indicator_of_mem hx]
      have h1 : (Y n x) ^ 2 ≤ (C * Real.sqrt (population n)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb n x) 2
      rw [mul_pow, Real.sq_sqrt (hpop n).le] at h1
      nlinarith [sq_nonneg (M x)]
    · rw [indicator_of_notMem hx, add_zero, ← sq_abs (Y n x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hYM x hx) 2
  have hle : ∫ x, (Y n x) ^ 2 ∂P n ≤
      ∫ x, (M x) ^ 2 ∂P n + C ^ 2 * (population n * (P n).real (E n)) := by
    calc ∫ x, (Y n x) ^ 2 ∂P n
        ≤ ∫ x, ((M x) ^ 2 +
            (E n).indicator (fun _ => C ^ 2 * population n) x) ∂P n :=
          integral_mono hYint (hMint.add hIint) hpt
      _ = ∫ x, (M x) ^ 2 ∂P n +
            C ^ 2 * (population n * (P n).real (E n)) := by
          rw [integral_add hMint hIint, integral_indicator_const _ (hE n),
            smul_eq_mul]
          ring
  have hx0 : 0 ≤ population n * (P n).real (E n) :=
    mul_nonneg (hpop n).le measureReal_nonneg
  have hC : C ^ 2 * (population n * (P n).real (E n)) < ε / 2 := by
    calc C ^ 2 * (population n * (P n).real (E n))
        ≤ (C ^ 2 + 1) * (population n * (P n).real (E n)) := by nlinarith
      _ < (C ^ 2 + 1) * (ε / (2 * (C ^ 2 + 1))) :=
          mul_lt_mul_of_pos_left hs hC1
      _ = ε / 2 := by field_simp
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (integral_nonneg fun x => sq_nonneg (Y n x))]
  linarith

end ParticleReview.Growing
