module

public import ParticleAdaptiveFitLimit
public import ParticleAdaptivePredictionMoment
public import ParticleAdaptivePairMoment
public import ParticleAdaptiveLocalizationRate

/-! # Target A step 4. Uniform root-population prediction comparison

Both predictions use the fitted row, its realized deletion order, the
same N−1 survivors and the same strict mass. Only the covariance changes.
The supremum includes the prediction at the last completed index. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter NestedSampling EvidenceBounds
open scoped MatrixOrder Matrix.Norms.L2Operator Topology
namespace ParticleReview
variable {d : ℕ} (M : Model d) {c C H : ℝ}

/-- The Borel leaf may vary deterministically with the row. One leaf
is used throughout that row's maximum. -/
theorem clippedPrediction_sequence (hc : 0 < c) (hcC : c ≤ C)
    (κ : ℝ) (hH : 0 ≤ H) (f : ℕ → Point d → ℝ)
    (hf : ∀ n, BB (f n)) (hb : ∀ n x, |f n x| ≤ 1) :
    let S := clippedRule M c C κ
    Tendsto (fun n => lpNorm (S.predictionMax c C κ n H (f n)) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
  intro S
  let l := Real.exp (-2*H/d)*c
  have hl : 0 < l := mul_pos (Real.exp_pos _) hc
  have hlC : l ≤ C := bandLower_le hc hcC hH
  let W := clippedFamily M hc hcC hH
  let E := clippedEnvelope M hc hcC κ hH
  let F := fun n (_ : Fin 1) => f n
  have hF (n) : ∀ i, Measurable (F n i) := fun _ => (hf n).meas
  have hB (n) : ∀ i x, |F n i x| ≤ 1 := fun _ => hb n
  obtain ⟨K,hK,hclose⟩ := WalkFamily.gaussian_close M hl hlC
  obtain ⟨B,_,hfour⟩ := S.predictionMax_moment W E (clippedSelects M hc hcC κ hH) κ
    (oracleSelects M hc hcC κ hH) hH 4 (by decide)
  have h4 n : MemLp (S.predictionMax c C κ n H (f n)) 4 (runLaw M.toSamplerData n) ∧
      lpNorm (S.predictionMax c C κ n H (f n)) 4 (runLaw M.toSamplerData n) ≤ B := by
    simpa only [Nat.cast_ofNat] using hfour (f n) (hf n) (hb n) n
  obtain ⟨D,_,hctrl⟩ := S.pairControl_moment W E (clippedSelects M hc hcC κ hH)
    (m := 1) 2 (by decide) hH
  apply adaptiveLocalization_rate M (fun n => S.predictionMax c C κ n H (f n))
    (fun n => (h4 n).1) (fun n => (h4 n).2) (B := D)
  intro δ hδ hu
  refine ⟨fun n => S.pairControl W (F n) δ n H, fun n => hctrl (F n) (hF n) (hB n) δ hδ hu n, ?_⟩
  have hr : 0 < δ / (2*K) := by positivity
  refine squeeze_zero (fun n => measureReal_nonneg) (fun n => measureReal_mono ?_)
    (clippedMatrix_uniform M hc hcC κ hH hr)
  intro ω hω
  by_contra hn
  change |S.pairControl W (F n) δ n H ω| < |S.predictionMax c C κ n H (f n) ω| at hω
  apply hω.not_ge
  rw [abs_of_nonneg (S.predictionMax_nonneg c C κ n H (f n) ω)]
  apply S.predictionMax_le
  intro k hk
  let X := S.live n ω k
  let o := (ω.2 k).1
  obtain ⟨hp,hq⟩ := clippedMatrix_horizon M c C κ hc hcC hH hk X o
  let p : covarianceInterval d l C := ⟨clippedMatrix M c C κ k X o,hp⟩
  let q : covarianceInterval d l C := ⟨oracleFit M c C κ ((k:ℝ)/population n),hq⟩
  have hdist : ‖p.val - q.val‖ ≤ δ/(2*K) :=
    le_of_not_gt fun h => hn ⟨k,hk,h⟩
  have hnear : W.Close p q δ := hclose p q δ (by
    have := (le_div_iff₀ (by positivity : 0 < 2*K)).mp hdist
    nlinarith)
  obtain ⟨z,hz⟩ := S.predictionGap_pair_le W c C κ n k ω hH hk (hF n) (hB n) 0
    (p := p) (r := q) rfl rfl hnear
  have ht := AdaptiveRule.survivor_grid_mem hH hk
  refine hz.trans (le_trans ?_ (le_abs_self _))
  apply add_le_add (S.le_pairMaximum W (hF n) (hB n) hδ hu ω ht z)
  exact mul_le_mul_of_nonneg_left ((add_le_add_right
    (div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 3) (Real.sqrt_nonneg _)) _).trans
    (S.le_pairError W n ω ht)) hδ.le

/-- A common envelope suffices for deterministic tests varying with the row.
The event maximum still uses the same test at every event of a given row. -/
theorem clippedPrediction_bounded (hc : 0 < c) (hcC : c ≤ C)
    (κ : ℝ) (hH : 0 ≤ H) (f : ℕ → Point d → ℝ) (hf : ∀ n, Measurable (f n))
    {B : ℝ} (hb : ∀ n x, |f n x| ≤ B) :
    let S := clippedRule M c C κ
    (∀ n, MemLp (S.predictionMax c C κ n H (f n)) 2 (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => lpNorm (S.predictionMax c C κ n H (f n)) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
  intro S
  let L := |B|+1
  have hL : 0 < L := by unfold L; positivity
  let g n x := f n x / L
  have bg (n x) : |g n x| ≤ 1 := by
    unfold g
    rw [abs_div,abs_of_pos hL,div_le_one hL]
    exact (hb n x).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have hg n : BB (g n) := ⟨(hf n).div_const L,1,bg n⟩
  have he n : S.predictionMax c C κ n H (f n) = |L| • S.predictionMax c C κ n H (g n) := by
    rw [← S.predictionMax_mul c C κ n H (hg n) L]
    exact congrArg (S.predictionMax c C κ n H) (funext fun x => (mul_div_cancel₀ (f n x) hL.ne').symm)
  simp_rw [he]
  refine ⟨fun n => ?_, ?_⟩
  · obtain ⟨_,_,hfour⟩ := clippedPrediction_fourth M hc hcC κ hH (hg n) (bg n)
    exact ((hfour n).1.mono_exponent (by norm_num : (2:ENNReal) ≤ 4)).const_smul _
  simp_rw [lpNorm_const_smul]
  simpa only [mul_zero] using
    (clippedPrediction_sequence M hc hcC κ hH g hg bg).const_mul (↑‖|L|‖₊ : ℝ)

/-- For every fixed bounded Borel test the L² norm of the maximum over
0 ≤ k ≤ ⌊NH⌋ of √N times the absolute survivor prediction difference
tends to zero on the original noise law. No fit rate is required. -/
theorem clippedPrediction_limit (hc : 0 < c) (hcC : c ≤ C)
    (κ : ℝ) (hH : 0 ≤ H) {f : Point d → ℝ} (hf : BB f) :
    let S := clippedRule M c C κ
    (∀ n, MemLp (S.predictionMax c C κ n H f) 2 (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => lpNorm (S.predictionMax c C κ n H f) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
  obtain ⟨_,hB⟩ := hf.bound
  exact clippedPrediction_bounded M hc hcC κ hH (fun _ => f) (fun _ => hf.meas) (fun _ => hB)

end ParticleReview
