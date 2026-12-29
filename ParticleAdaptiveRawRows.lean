module

public import ParticleAdaptiveRawActivation
public import ParticleAdaptiveSuccess

/-! # The two unclipped rows

For the oracle the agreement is deterministic. The empirical rule and
its clipped reference agree outside the activation event. In particular
the probability of any fallback, or of a miss below the cap by a fixed
margin, tends to zero. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview
variable {d n : ℕ} {c C κ H : ℝ}

def rawOracleRule (M : Model d) (κ : ℝ) : AdaptiveRule M :=
  gaussianRule M (fun n k _ => κ • oracleCov M ((k:ℝ)/population n))
    (fun _ _ => measurable_const)

namespace RawBand
variable {M : Model d} (h : RawBand M κ H c C)
include h

theorem oracle_agreement (hH : 0 ≤ H) (ω : Noise M.toSamplerData n) :
    (rawOracleRule M κ).PrefixAgreement (oracleRule M c C κ) ω (completed n H) := by
  have hs (k : ℕ) (hk : k ≤ completed n H) (X : Label n → Point d) (o : OrderCode n) :
      (rawOracleRule M κ).select n k X o = (oracleRule M c C κ).select n k X o := by
    rw [oracleRule_select,h.oracleFit_eq (AdaptiveRule.survivor_grid_mem hH hk)]
    rfl
  obtain ⟨hl,hb⟩ := (rawOracleRule M κ).agreement_of_select (oracleRule M c C κ)
    (K := completed n H) ω (fun k hk => hs k hk _ _)
  exact ⟨hl,hb⟩

/-- Each sampler is coupled to its own reference row. -/
theorem reference (hH : 0 ≤ H) {A : AdaptiveRule M}
    (hA : A = rawRule M κ ∨ A = rawOracleRule M κ) :
    ∃ S : AdaptiveRule M, (S = clippedRule M c C κ ∨ S = oracleRule M c C κ) ∧
      ∀ n ω, ω ∉ clipActivation M c C κ H n → A.PrefixAgreement S ω (completed n H) := by
  rcases hA with rfl|rfl
  · exact ⟨_,.inl rfl,fun _ _ ha => h.agreement ha⟩
  · exact ⟨_,.inr rfl,fun _ ω _ => h.oracle_agreement hH ω⟩

end RawBand

/-- Probability of needing the identity fallback on the actual raw run,
including at the fit for birth ⌊NH⌋+1. -/
theorem rawFallback_tendsto (M : Model d) (hκ : 0 < κ) (hH : 0 ≤ H) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ∃ k ≤ completed n H,
      let X := (rawRule M κ).live n ω k
      (empiricalCov (X ∘ (victim M.toSamplerData X (ω.2 k).1).succAbove)).det = 0})
      atTop (𝓝 0) := by
  obtain ⟨c,C,h⟩ := rawBand_exists M hκ H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.activation_tendsto hH)
    (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_)
  rintro ω ⟨k,hk,he⟩
  by_contra ha
  have hd := (h.raw_posDef ha hk).det_pos.ne'
  exact hd (by rw [Matrix.det_smul,he,mul_zero])

/-- The covariance used by the raw algorithm, with its fallback, converges
uniformly in probability to the unscaled oracle multiplied by κ. -/
theorem rawMatrix_uniform (M : Model d) (hκ : 0 < κ) (hH : 0 ≤ H) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ∃ k ≤ completed n H,
      ε < ‖rawMatrix M κ ((rawRule M κ).live n ω k) (ω.2 k).1 -
        κ • oracleCov M ((k:ℝ)/population n)‖}) atTop (𝓝 0) := by
  obtain ⟨c,C,h⟩ := rawBand_exists M hκ H
  have ht := (h.activation_tendsto hH).add (clippedMatrix_uniform M h.pos h.lt.le κ hH hε)
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => measureReal_nonneg) (fun n => le_trans (measureReal_mono ?_) (measureReal_union_le _ _))
  rintro ω ⟨k,hk,he⟩
  by_cases ha : ω ∈ clipActivation M c C κ H n
  · exact .inl ha
  refine .inr ⟨k,hk,?_⟩
  have heq := not_ne_iff.mp (fun hne => ha ⟨k,hk,hne⟩)
  rw [rawMatrix,rawFit_eq_of_posDef (h.raw_posDef ha hk),
    (h.agreement ha).live _ (Nat.le_succ_of_le hk)] at he
  rw [heq,h.oracleFit_eq (AdaptiveRule.survivor_grid_mem hH hk)]
  exact he

/-- Simultaneous strict clearance below a fixed cap, without a rate. -/
theorem rawFailure_tendsto (M : Model d) (hκ : 0 < κ) {B : ℝ} (hB : 0 ≤ B) (hBH : B < H) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real
      {ω | ∃ b ∈ Icc 0 B, (rawRule M κ).hitSuccess H b n ω = false}) atTop (𝓝 0) := by
  obtain ⟨c,C,h⟩ := rawBand_exists M hκ H
  have hH := hB.trans hBH.le
  let S := clippedRule M c C κ
  obtain ⟨D,_,hd⟩ := S.hit_failure_bound κ h.pos h.lt.le (.inl rfl) hB hBH 1 Nat.one_pos
  have hn : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have ht := (h.activation_tendsto hH).add ((Real.tendsto_sqrt_atTop.comp hn).const_div_atTop D)
  rw [zero_add] at ht
  simp_rw [AdaptiveRule.hit_failure_set _ hB]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => measureReal_nonneg) (fun n => ?_)
  specialize hd n
  rw [pow_one] at hd
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add le_rfl hd))
  intro ω hω
  by_cases ha : ω ∈ clipActivation M c C κ H n
  · exact .inl ha
  exact .inr (hω.trans_eq ((h.agreement ha).currentMass _ le_rfl))

end ParticleReview
