module

public import ParticleAdaptiveRawCutoffs
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-! # Prior conull sets on the two raw rows

Historical domination gives zero expected record mass in a prior null
Borel set whenever a deterministic envelope exists on every horizon.
Every live label at event k is counted in the record through k, with
ties and repeated positions. A countable collection of banded Gaussian
rules agrees with the actual rule on each finite prefix, so the same
probability-one set serves all indices. Births and deletions are live
labels of adjacent clouds. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview
variable {d : ℕ}

namespace AdaptiveRule
variable {M : Model d} (S : AdaptiveRule M)

/-- On one stream, if every live label lies in D at every index then so do
birth k+1, the victim's label in the next cloud, and deletion k+1, a label
of the current cloud. -/
theorem conull_of_live {n : ℕ} {ω : Noise M.toSamplerData n} {D : Set (Point d)}
    (h : ∀ k i, S.live n ω k i ∈ D) (k : ℕ) :
    (∀ i, S.live n ω k i ∈ D) ∧ S.birth n ω (k+1) ∈ D ∧ S.deleted n ω (k+1) ∈ D := by
  refine ⟨h k,?_,h k _⟩
  have hb := h (k+1) (victim M.toSamplerData (S.live n ω k) (ω.2 k).1)
  simp only [live,Function.update_self] at hb
  exact hb

/-- With envelopes on every fixed horizon, all live labels at all finite
indices lie in a prior conull Borel set on one probability-one set of the
row. The record through k includes every live label at k. -/
theorem ae_live_conull (hE : ∀ H : ℝ, 0 ≤ H → Nonempty (S.Envelope H))
    {D : Set (Point d)} (hD : MeasurableSet D) (hd : ∀ᵐ x ∂M.prior, x ∈ D) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ k i, S.live n ω k i ∈ D := by
  let f := (Dᶜ).indicator (1 : Point d → ℝ)
  have hf : Measurable f := measurable_one.indicator hD.compl
  have hn : 0 ≤ f := indicator_nonneg fun _ _ => zero_le_one
  have hb (x : Point d) : |f x| ≤ 1 := by by_cases hx : x ∈ Dᶜ <;> simp [f,hx]
  have hz : M.prior.real Dᶜ = 0 := by
    rw [measureReal_def,show M.prior Dᶜ = 0 from ae_iff.mp hd,ENNReal.toReal_zero]
  refine ae_all_iff.mpr fun k => ?_
  obtain ⟨E⟩ := hE k (Nat.cast_nonneg k)
  have hk : k ≤ ⌈population n * (k:ℝ)⌉₊ := by
    have hN : 1 ≤ population n := by unfold population; linarith [(Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) k) hN).trans
      (Nat.le_ceil _)
  have hi := S.integral_recordMean_indicator_le E n k hk hD.compl
  rw [hz,mul_zero] at hi
  have hr (ω : Noise M.toSamplerData n) : 0 ≤ S.recordMean n ω k f :=
    S.recordMean_nonneg n ω k hn
  have h0 := (integral_eq_zero_iff_of_nonneg hr (S.integrable_recordMean n k hf hb)).mp
    (le_antisymm hi (integral_nonneg hr))
  filter_upwards [h0] with ω hω i
  have hω : S.recordMean n ω k f = 0 := hω
  by_contra hx
  rw [S.recordMean_eq_liveMean_add_deleted] at hω
  have h1 : 0 < S.liveMean n ω k f := by
    unfold liveMean
    refine div_pos (Finset.sum_pos' (fun j _ => hn _) ⟨i,Finset.mem_univ i,?_⟩) (by positivity)
    rw [show f (S.live n ω k i) = 1 from indicator_of_mem (show _ ∈ Dᶜ from hx) _]
    exact one_pos
  have h2 : 0 ≤ (∑ j ∈ Finset.range k, f (S.deleted n ω (j+1))) / population n :=
    div_nonneg (Finset.sum_nonneg fun _ _ => hn _) (by unfold population; positivity)
  linarith

end AdaptiveRule

/-- A countable collection of rules with fixed spectral bands, hence with
envelopes on every horizon, covers every finite prefix of every stream of a
Gaussian rule whose fit is positive definite at every input. Rule m keeps
the fit inside [1/(m+2),m+2] and otherwise uses the identity. Agreement
includes the cloud after event j+1. -/
theorem gaussianRule_cover (M : Model d)
    (B : (n k : ℕ) → (Fin (n+1) → Point d) → Matrix (Fin d) (Fin d) ℝ)
    (hm : ∀ n k, Measurable (B n k)) (hp : ∀ n k X, (B n k X).PosDef) :
    ∃ R : ℕ → AdaptiveRule M, (∀ m (H : ℝ), 0 ≤ H → Nonempty ((R m).Envelope H)) ∧
      ∀ (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ), ∃ m, ∀ k ≤ j+1,
        (R m).live n ω k = (gaussianRule M B hm).live n ω k := by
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
  refine ⟨R,fun m H _ => ?_,fun n ω j => ?_⟩
  · have hb : InGaussianBand M (R m) (c m) (C m) H := by
      intro n k _ X o
      refine ⟨D m n k (X ∘ (victim M.toSamplerData X o).succAbove),?_,rfl⟩
      unfold D
      split
      · assumption
      · exact h1 m
    exact ⟨gaussianEnvelope M (hc m) ((hl m).trans (hC m)) hb⟩
  · let A (k : ℕ) := B n k (S.live n ω k ∘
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
    exact ⟨m,((R m).agreement_of_select S ω (K := j) (fun k hk => by
      change gaussianSchedule M (if A k ∈ K m then A k else 1) = gaussianSchedule M (A k)
      rw [ite_eq_left (hs k hk)])).1⟩

/-- For a Gaussian rule with positive definite fit at every input, including
fallback values, every live label, birth and deletion lies in a prior conull
Borel set at all indices simultaneously, almost surely on each row. -/
theorem gaussianRule_live_conull (M : Model d)
    (B : (n k : ℕ) → (Fin (n+1) → Point d) → Matrix (Fin d) (Fin d) ℝ)
    (hm : ∀ n k, Measurable (B n k)) (hp : ∀ n k X, (B n k X).PosDef)
    {D : Set (Point d)} (hD : MeasurableSet D) (hd : ∀ᵐ x ∂M.prior, x ∈ D) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ k,
      (∀ i, (gaussianRule M B hm).live n ω k i ∈ D) ∧
        (gaussianRule M B hm).birth n ω (k+1) ∈ D ∧
        (gaussianRule M B hm).deleted n ω (k+1) ∈ D := by
  obtain ⟨R,hE,hc⟩ := gaussianRule_cover M B hm hp
  filter_upwards [ae_all_iff.mpr fun m => (R m).ae_live_conull (hE m) hD hd n] with ω hω
  apply AdaptiveRule.conull_of_live
  intro k i
  obtain ⟨m,he⟩ := hc n ω k
  rw [← he k (Nat.le_succ k)]
  exact hω m k i

/-- On the raw survivor rule and on its oracle, with the original row law,
one probability-one set carries every live state, every birth and every
deletion into the given prior conull Borel set at all finite indices. -/
theorem raw_live_conull (M : Model d) {κ : ℝ} (hκ : 0 < κ) (A : AdaptiveRule M)
    (hA : A = rawRule M κ ∨ A = rawOracleRule M κ) {D : Set (Point d)}
    (hD : MeasurableSet D) (hd : ∀ᵐ x ∂M.prior, x ∈ D) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ k,
      (∀ i, A.live n ω k i ∈ D) ∧ A.birth n ω (k+1) ∈ D ∧ A.deleted n ω (k+1) ∈ D := by
  rcases hA with rfl|rfl
  · exact gaussianRule_live_conull M _ _ (fun n _ => rawFit_posDef κ n) hD hd n
  · exact gaussianRule_live_conull M _ _ (fun n k _ =>
      (oracleCov_posDef M (show 0 ≤ (k:ℝ)/population n by unfold population; positivity)).smul hκ)
      hD hd n

end ParticleReview
