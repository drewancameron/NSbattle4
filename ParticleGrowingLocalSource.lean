module

public import ParticleGrowingError
public import ParticleGrowingMesh
public import RefreshDifferenceClass
import all RefreshDifferenceSource
import WordDifferenceSource
import RefreshDrift

/-! # G4.29–30 for growing batches

The common strict inflow prefix can be arbitrarily long. It affects
the entropy, but contributes no displacement to the prior radius.
The source includes initialization and all innovations of each batch.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real NestedSampling
open scoped Topology
namespace ParticleReview.Growing
variable {d m k l : ℕ} {M : Model d} (S : RefreshSchedule M) {δ : ℝ}

/-- Normalize the paired word difference to the unit envelope. -/
def halfDifference (F : Fin m → Point d → ℝ) (z : WordDifferenceIndex m k l δ) :=
  fun x => S.wordDifferenceTest F z x / 2

variable {F : Fin m → Point d → ℝ} (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
include hf hb

theorem halfDifference_properties (hrev : S.Reversible) (hδ : 0 ≤ δ)
    (z : WordDifferenceIndex m k l δ) :
    Measurable (halfDifference S F z) ∧ (∀ x, |halfDifference S F z x| ≤ 1) ∧
    (∫ x, |halfDifference S F z x| ∂M.prior) ≤ (wordDifferenceRadius M k δ)^2 := by
  obtain ⟨hm,hh⟩ := S.wordDifferenceTest_properties hf hb z
  refine ⟨hm.div_const _,fun x => ?_,?_⟩
  · rw [halfDifference, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hh x]
  · simp only [halfDifference, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), integral_div]
    linarith only [S.integral_abs_wordDifferenceTest_le hrev hf hb hδ z]

theorem halfDifference_prepend (z : WordDifferenceIndex m k l δ) (a : Icc (0:ℝ) 1) :
    halfDifference S F (z.prepend a) =
      cutTest M a (refreshProduct M S.moves a (halfDifference S F z)) := by
  have he : halfDifference S F z = fun x => (2:ℝ)⁻¹ * S.wordDifferenceTest F z x := by
    funext x
    rw [halfDifference,inv_mul_eq_div]
  rw [he, refreshProduct_const_mul]
  funext x
  rw [halfDifference, S.wordDifferenceTest_prepend hf hb]
  by_cases h : M.mass x < a <;> simp [refreshWordTest, cutTest, h, inv_mul_eq_div]

/-- One majorant for all choices of the paired parameters and prefix. -/
theorem halfDifference_source [NeZero m] (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H)
    (hδ : 0 ≤ δ) (k l : ℕ) {n : ℕ} (κ : Width n) (hκ : fraction κ ≤ 1/2) :
    ∃ Y : Noise M κ → ℝ, 0 ≤ Y ∧ MemLp Y 2 (runLaw M κ) ∧
      lpNorm Y 2 (runLaw M κ) ≤
        chainConstant M H 2 * (2*fullWordEntropyConstant M m*((k:ℝ)+1)^2) *
          (sourcePsi (wordDifferenceRadius M k δ) + sourceRho n) * ((l:ℝ)+1)^2 ∧
      ∀ (ω : Noise M κ) (j : ℕ), time κ j ≤ H → ∀ z : WordDifferenceIndex m k l δ,
        |sourceNumerator S κ (halfDifference S F z) j ω| / sqrt (population n) ≤ Y ω := by
  let w := fullWordEntropyConstant M m
  let v := 2*w*((k:ℝ)+l+1)^2
  let σ := wordDifferenceRadius M k δ
  have hw : 1 ≤ w := one_le_fullWordEntropyConstant M m
  have hv : 1 ≤ v := one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_pow₀ (by simp; positivity))
  have hv' : 0 ≤ v := zero_le_one.trans hv
  have hs : sqrt v ≤ v := sqrt_le_iff.mpr ⟨hv', by nlinarith [mul_nonneg hv' (sub_nonneg.mpr hv)]⟩
  have hσ (z : WordDifferenceIndex m k l δ) : lpNorm (halfDifference S F z) 2 M.prior ≤ σ := by
    have he := lpNorm_fun_div_natCast (by decide : (2:ℕ) ≠ 0) (S.wordDifferenceTest F z) 2 M.prior
    norm_num at he
    unfold halfDifference; rw [he]
    unfold σ
    linarith only [S.lpNorm_wordDifferenceTest_le hrev hf hb hδ z]
  obtain ⟨Y,hy,hm,hl,hY⟩ := localized_source_rate S (S.invariant_moves hrev)
    (S.wordDifferenceSourceBrackets hrev F k l δ hf hb) κ hκ 2 (by decide) hH
    (fun z => (S.wordDifferenceTest_properties hf hb z).1.div_const _) hσ (min_le_left ..)
    hv (wordDifferenceTemplate_log_card M k l)
  norm_num only [Nat.cast_ofNat] at hm hl
  refine ⟨Y,hy,hm,hl.trans ?_,fun ω j hj z =>
    (sourceNumerator_le_sourceMaximum S κ _ ω (index_le_ceil κ j hj)).trans (hY ω z)⟩
  have hc := chainConstant_nonneg M hH 2
  have hx : 0 ≤ sourcePsi σ := sourcePsi_nonneg (wordDifferenceRadius_nonneg M k δ)
  have hr := sourceRho_nonneg n
  refine (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right hs hx) _) hc).trans ?_
  rw [← mul_add]
  calc
    _ ≤ chainConstant M H 2 * ((2*w*(((k:ℝ)+1)*((l:ℝ)+1))^2) *
        (sourcePsi σ + sourceRho n)) := by
      unfold v
      gcongr
      nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) l]
    _ = _ := by unfold w σ; ring

end ParticleReview.Growing
