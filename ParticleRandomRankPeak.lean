module

public import ParticleRandomRankStopped

/-! # A uniform rank cut near the essential supremum

The peak need not be attained. At a fixed precision it suffices that a
set of positive prior mass lies within that precision of one. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling
open scoped Topology
namespace ParticleReview.RandomRank
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*} [MeasurableSpace E]
  (P : Conull.Presentation S (E × ℝ)) {μ : Measure E} [IsProbabilityMeasure μ]
  {K : Fin M.T → Kernel (E × ℝ) (E × ℝ)} {L : E → ℝ}

theorem peak_cut (h : P.Realizes (μ.prod unitDraw) (rank μ L) K)
    (hpeak : ∀ ε : ℝ, 0 < ε → 0 < μ.real {x | 1 - ε < L x})
    (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ y ∂P.prior, P.rank y < r B → 1 - ε < L y.1 := by
  obtain ⟨B,hB,hsmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const (hpeak ε he))).exists
  refine ⟨B,hB,?_⟩
  rw [h.1,h.2.1]
  filter_upwards [ae_coordinate μ] with y hy
  intro hr
  by_contra! hl
  have h₀ : above μ L (1-ε) ≤ above μ L (L y.1) := above_antitone μ L hl
  have h₁ : above μ L (L y.1) ≤ rank μ L y :=
    le_add_of_nonneg_right (mul_nonneg hy.1.le measureReal_nonneg)
  exact hsmall.not_ge ((h₀.trans h₁).trans hr.le)

end ParticleReview.RandomRank
