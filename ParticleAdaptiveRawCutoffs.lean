module

public import ParticleAdaptiveRawRows
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-! # Almost sure positivity of both log arguments on each raw row

Localize the actual positive definite matrices, including fallback values.
A countable collection of bounded rules covers every finite trajectory
prefix. This is separate from the large-population activation estimate. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview
variable {d : ℕ} (M : Model d)

/-- A positive definite Gaussian fit at every input suffices for positive
current and revealed cutoffs at all finite times on one probability-one set. -/
theorem gaussianRule_positiveCutoffs
    (B : (n k : ℕ) → (Fin (n+1) → Point d) → Matrix (Fin d) (Fin d) ℝ)
    (hm : ∀ n k, Measurable (B n k)) (hp : ∀ n k X, (B n k X).PosDef) :
    (gaussianRule M B hm).PositiveCutoffs := by
  classical
  let S := gaussianRule M B hm
  let C (m : ℕ) : ℝ := m + 2
  let c (m : ℕ) := 1 / C m
  have hC (m) : 1 ≤ C m := by unfold C; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hc (m) : 0 < c m := one_div_pos.mpr (zero_lt_one.trans_le (hC m))
  have hl (m) : c m ≤ 1 := (div_le_one (zero_lt_one.trans_le (hC m))).mpr (hC m)
  let K (m : ℕ) := covarianceInterval d (c m) (C m)
  have h1 (m) : 1 ∈ K m := by
    constructor
    · simpa using smul_le_smul_of_nonneg_right (hl m)
        (zero_le_one : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ 1)
    · simpa using smul_le_smul_of_nonneg_right (hC m)
        (zero_le_one : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ 1)
  let D (m n k : ℕ) (X : Fin (n+1) → Point d) := if B n k X ∈ K m then B n k X else 1
  have hD (m n k) : Measurable (D m n k) :=
    Measurable.ite (isClosed_Icc.measurableSet.preimage (hm n k)) (hm n k) measurable_const
  let R (m) := gaussianRule M (D m) (hD m)
  have hr (m) : (R m).PositiveCutoffs := by
    apply AdaptiveRule.positiveCutoffs
    intro H _
    have hb : InGaussianBand M (R m) (c m) (C m) H := by
      intro n k _ X o
      refine ⟨D m n k (X ∘ (victim M.toSamplerData X o).succAbove),?_,rfl⟩
      unfold D
      split
      · assumption
      · exact h1 m
    exact ⟨gaussianEnvelope M (hc m) ((hl m).trans (hC m)) hb⟩
  intro n
  filter_upwards [ae_all_iff.mpr (fun m => hr m n)] with ω hω j
  let A (k : ℕ) := B n k (S.live n ω k ∘
    (victim M.toSamplerData (S.live n ω k) (ω.2 k).1).succAbove)
  have hA (k) : (A k).PosDef := hp _ _ _
  have hK := ((finite_Iic j).image A).isCompact
  obtain ⟨m,hsub⟩ := compact_spectral_band hK (spectrum ℝ)
    (upperHemicontinuous_spectrum ℝ _) (fun _ _ => spectrum.isCompact _)
    (by rintro _ ⟨k,_,rfl⟩ _ hx; exact (hA k).isStrictlyPositive.spectrum_pos hx)
  have hs (k) (hk : k ≤ j) : A k ∈ K m := by
    have h : spectrum ℝ (A k) ⊆ Ioo (c m) (C m) := hsub ⟨k,hk,rfl⟩
    have ha := (hA k).isHermitian.isSelfAdjoint
    constructor
    · rw [← Algebra.algebraMap_eq_smul_one,algebraMap_le_iff_le_spectrum ha]
      exact fun _ hx => (h hx).1.le
    · rw [← Algebra.algebraMap_eq_smul_one,le_algebraMap_iff_spectrum_le ha]
      exact fun _ hx => (h hx).2.le
  have he := ((R m).agreement_of_select S ω (K := j) (fun k hk => by
    change gaussianSchedule M (if A k ∈ K m then A k else 1) = gaussianSchedule M (A k)
    rw [ite_eq_left (hs k hk)])).1
  have hcur (k) (hk : k ≤ j) : 0 < S.currentMass n ω k := by
    simpa only [AdaptiveRule.currentMass,he _ (Nat.le_succ_of_le hk)] using (hω m k).1
  refine ⟨hcur j le_rfl,?_⟩
  cases j with
  | zero => simp [AdaptiveRule.revealedMass]
  | succ j => rw [S.revealedMass_succ]; exact hcur j (Nat.le_succ _)

theorem rawRule_positiveCutoffs (κ : ℝ) : (rawRule M κ).PositiveCutoffs :=
  gaussianRule_positiveCutoffs M _ _ (fun n _ => rawFit_posDef κ n)

theorem rawOracleRule_positiveCutoffs {κ : ℝ} (hκ : 0 < κ) :
    (rawOracleRule M κ).PositiveCutoffs :=
  gaussianRule_positiveCutoffs M _ _ (fun n k _ =>
    (oracleCov_posDef M (show 0 ≤ (k:ℝ)/population n by unfold population; positivity)).smul hκ)

end ParticleReview
