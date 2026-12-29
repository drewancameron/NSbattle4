module

public import SourceRateLimits
public import ParticleGrowingChain
public import RefreshWordBrackets

/-! # Source bounds for the full mixed-word orbit

For each fixed leaf family, row and depth, one Lᵖ majorant covers all
parameters in [0,1], all leaves and all completed batches through the ceiling,
including initialization. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open NestedSampling
namespace ParticleReview.Growing
variable {d m : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- G4.18 for every positive integer order and the entire real-parameter mixed-word
class. For fractions at most half, one constant covers all rows, depths and
Borel leaves in the unit envelope. -/
theorem wordSource_bound [NeZero m]
    (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (p : ℕ) (hp : 0 < p)
    {H : ℝ} (hH : 0 ≤ H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ j : ℕ, ∀ {n : ℕ} (k : Width n), fraction k ≤ 1/2 →
        ∃ Y : Noise M k → ℝ, 0 ≤ Y ∧ MemLp Y p (runLaw M k) ∧
          lpNorm Y p (runLaw M k) ≤ B*((j:ℝ)+1)^2 ∧
          ∀ (ω : Noise M k) (z : WordOrbitIndex m j) (l : ℕ), l ≤ ⌈H / fraction k⌉₊ →
            |sourceNumerator S k (S.wordOrbitTest F z) l ω| / sqrt (population n) ≤ Y ω := by
  obtain ⟨R,hR⟩ := sourceRho_bddAbove
  have hR' : 0 ≤ R := (sourceRho_nonneg 0).trans (hR (mem_range_self 0))
  let c := chainConstant M H p
  let w := fullWordEntropyConstant M m
  have hc : 0 ≤ c := chainConstant_nonneg M hH p
  have hw : 1 ≤ w := one_le_fullWordEntropyConstant M m
  refine ⟨c * (1+R) * w, by positivity, ?_⟩
  intro F hF hb j n k hk
  let v := w*((j:ℝ)+1)^2
  have hv : 1 ≤ v := one_le_mul_of_one_le_of_one_le hw (one_le_pow₀ (by simp))
  have hv' : 0 ≤ v := zero_le_one.trans hv
  have hsv : sqrt v ≤ v := (Real.sqrt_le_iff).mpr ⟨hv', by nlinarith [mul_nonneg hv' (sub_nonneg.mpr hv)]⟩
  have prop := S.wordOrbitTest_properties hF hb (k := j)
  obtain ⟨Y,hn,hm,hh,hy⟩ := localized_source_rate S hInv
    (S.fullWordSourceBrackets hInv F j hF hb) k hk p hp hH
    (fun i => (prop i).1) (σ := 1) (fun i =>
      (lpNorm_mono_real (memLp_const (1:ℝ)) (prop i).2).trans_eq (by simp))
    le_rfl hv (fun l => RefreshSchedule.invariantWordTemplate_log_card M m j l (Nat.pos_of_ne_zero (NeZero.ne m)))
  refine ⟨Y,hn,hm,hh.trans ?_,fun ω z _ hj =>
    (sourceNumerator_le_sourceMaximum S k _ ω hj).trans (hy ω z)⟩
  simp only [sourcePsi, log_one, sub_zero, sqrt_one, mul_one]
  change c*(sqrt v + v*sourceRho n) ≤ _
  calc
    _ ≤ c*(v + v*R) := mul_le_mul_of_nonneg_left
      (add_le_add hsv (mul_le_mul_of_nonneg_left (hR (mem_range_self n)) hv')) hc
    _ = _ := by dsimp [v]; ring

end ParticleReview.Growing
