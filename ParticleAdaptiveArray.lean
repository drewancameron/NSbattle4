module

public import ParticleAdaptiveComparison

/-! # Predictable drift comparison for deterministic arrays of tests

A separate deterministic leaf may be used at every event. Bound the
accumulated absolute error in L² by choosing the largest *deterministic*
row norm before evaluating a realized path. In particular the source
estimates require no entropy bound for the collection of leaves. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter NestedSampling EvidenceBounds
open scoped Topology
namespace ParticleReview
variable {d : ℕ} (M : Model d) {c C H : ℝ}

/-- Sum of absolute prediction errors in root-population record units.
Including the last pre-birth index covers every fractional endpoint. -/
def predictionSum (c C κ H : ℝ) (n : ℕ) (f : ℕ → Point d → ℝ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  (∑ k : Fin (completed n H + 1), (clippedRule M c C κ).predictionGap c C κ n k (f k) ω) /
    population n

/-- Every uniformly bounded deterministic Borel array, including tests
sampled from a backward curve, has vanishing accumulated prediction gap.
No time regularity is required for this replacement alone. -/
theorem clippedPrediction_array (hc : 0 < c) (hcC : c ≤ C)
    (κ : ℝ) (hH : 0 ≤ H) (f : ℕ → ℕ → Point d → ℝ)
    (hf : ∀ n k, Measurable (f n k)) {B : ℝ} (hb : ∀ n k x, |f n k x| ≤ B) :
    (∀ n, MemLp (predictionSum M c C κ H n (f n)) 2 (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => lpNorm (predictionSum M c C κ H n (f n)) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
  let S := clippedRule M c C κ
  let μ := runLaw M.toSamplerData
  let X (n) (k : Fin (completed n H + 1)) := S.predictionMax c C κ n H (f n k)
  let b n k := lpNorm (X n k) 2 (μ n)
  have hbb n k : BB (f n k) := ⟨hf n k,B,hb n k⟩
  have hm n k : MemLp (X n k) 2 (μ n) :=
    (clippedPrediction_limit M hc hcC κ hH (hbb _ _)).1 n
  have hmax (n) : ∃ j, ∀ k, b n k ≤ b n j := by
    obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (b n)
    exact ⟨j,fun k => (Finset.le_sup' (b n) (Finset.mem_univ k)).trans_eq hj⟩
  choose j hj using hmax
  have ht : Tendsto (fun n => b n (j n)) atTop (𝓝 0) :=
    (clippedPrediction_bounded M hc hcC κ hH (fun n => f n (j n))
      (fun n => hf n _) (fun n => hb n _)).2
  have hbound (n) : MemLp (predictionSum M c C κ H n (f n)) 2 (μ n) ∧
      lpNorm (predictionSum M c C κ H n (f n)) 2 (μ n) ≤ (H+1)*b n (j n) := by
    let N := population n
    have hN : 0 < N := by unfold N population; positivity
    let Y := N⁻¹ • ∑ k, X n k
    have hY : MemLp Y 2 (μ n) :=
      (memLp_finsetSum' _ (fun k _ => hm n k)).const_smul _
    have hdom ω : ‖predictionSum M c C κ H n (f n) ω‖ ≤ Y ω := by
      have hpos : 0 ≤ predictionSum M c C κ H n (f n) ω :=
        div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hN.le
      rw [Real.norm_of_nonneg hpos, predictionSum, div_eq_inv_mul]
      simp only [Y, Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
        Finset.le_sup' (fun i : Fin (completed n H + 1) =>
          S.predictionGap c C κ n i (f n k) ω) (Finset.mem_univ k)) (inv_nonneg.mpr hN.le)
    have hmeas : Measurable (predictionSum M c C κ H n (f n)) :=
      (Finset.measurable_fun_sum (Finset.univ : Finset (Fin (completed n H + 1))) fun k _ =>
        S.measurable_predictionGap c C κ n k (hbb n k)).div_const (population n)
    refine ⟨hY.mono' hmeas.aestronglyMeasurable (ae_of_all _ hdom), (lpNorm_mono_real hY hdom).trans ?_⟩
    unfold Y
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN)]
    apply (mul_le_mul_of_nonneg_left ((lpNorm_sum_le (s := Finset.univ) (fun k _ => hm n k)
      (by norm_num)).trans (Finset.sum_le_sum (fun k _ => hj n k))) (inv_nonneg.mpr hN.le)).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add_one]
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ lpNorm_nonneg
    rw [inv_mul_le_iff₀ hN]
    have hn : 1 ≤ N := by unfold N population; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hfloor : (completed n H : ℝ) ≤ N*H := Nat.floor_le (mul_nonneg hN.le hH)
    linarith
  exact ⟨fun n => (hbound n).1,squeeze_zero (fun _ => lpNorm_nonneg)
    (fun n => (hbound n).2) (by simpa using ht.const_mul (H+1))⟩

end ParticleReview
