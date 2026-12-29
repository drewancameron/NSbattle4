module

public import SourceRateLimits
public import ParticleBatchChain
public import RefreshWordBrackets

/-! # Source bounds for the full mixed-word orbit

For each fixed leaf family, row and depth, one Lᵖ majorant covers all
parameters in [0,1], all leaves and all completed batches through the ceiling,
including initialization. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open NestedSampling
namespace ParticleReview.Batch
variable {d m : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- G4.18 for every positive integer order and the entire real-parameter mixed-word
class. One constant works for all rows, depths and Borel leaves in the unit envelope. -/
theorem wordSource_bound [NeZero m]
    (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (p : ℕ) (hp : 0 < p)
    {H : ℝ} (hH : 0 ≤ H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ k n : ℕ,
        ∃ Y : Noise M n → ℝ, 0 ≤ Y ∧ MemLp Y p (runLaw M n) ∧
          lpNorm Y p (runLaw M n) ≤ B*((k:ℝ)+1)^2 ∧
          ∀ (ω : Noise M n) (z : WordOrbitIndex m k) (j : ℕ), j ≤ ⌈population (n+1)*H⌉₊ →
            |sourceNumerator S n (S.wordOrbitTest F z) j ω| / sqrt (population (n+1)) ≤ Y ω := by
  obtain ⟨R,hR⟩ := sourceRho_bddAbove
  have hR' : 0 ≤ R := (sourceRho_nonneg 0).trans (hR (mem_range_self 0))
  let c := chainConstant M H p
  let w := fullWordEntropyConstant M m
  have hc : 0 ≤ c := chainConstant_nonneg M hH p
  have hw : 1 ≤ w := one_le_fullWordEntropyConstant M m
  refine ⟨c * (1+R) * w, by positivity, ?_⟩
  intro F hF hb k n
  let v := w*((k:ℝ)+1)^2
  have hv : 1 ≤ v := one_le_mul_of_one_le_of_one_le hw (one_le_pow₀ (by simp))
  have hv' : 0 ≤ v := zero_le_one.trans hv
  have hsv : sqrt v ≤ v := (Real.sqrt_le_iff).mpr ⟨hv', by nlinarith [mul_nonneg hv' (sub_nonneg.mpr hv)]⟩
  have prop := S.wordOrbitTest_properties hF hb (k := k)
  obtain ⟨Y,hn,hm,hh,hy⟩ := localized_source_rate S hInv
    (S.fullWordSourceBrackets hInv F k hF hb) n p hp hH
    (fun i => (prop i).1) (σ := 1) (fun i =>
      (lpNorm_mono_real (memLp_const (1:ℝ)) (prop i).2).trans_eq (by simp))
    le_rfl hv (fun j => RefreshSchedule.invariantWordTemplate_log_card M m k j (Nat.pos_of_ne_zero (NeZero.ne m)))
  refine ⟨Y,hn,hm,hh.trans ?_,fun ω z _ hj =>
    (sourceNumerator_le_sourceMaximum S n _ ω hj).trans (hy ω z)⟩
  simp only [sourcePsi, log_one, sub_zero, sqrt_one, mul_one]
  change c*(sqrt v + v*sourceRho (n+1)) ≤ _
  calc
    _ ≤ c*(v + v*R) := mul_le_mul_of_nonneg_left
      (add_le_add hsv (mul_le_mul_of_nonneg_left (hR (mem_range_self (n+1))) hv')) hc
    _ = _ := by dsimp [v]; ring

end ParticleReview.Batch
