module

public import ParticleAdaptiveComparison
public import ParticleAdaptiveLocalWords
import RefreshApplications

/-! # Freezing the Gaussian schedule inside one drift cell

First replace the selected covariance by the oracle matrix at k/N on the
same cloud. For fixed 0 < s < H the two inflow letters, one at the grid
matrix and mass q and the other at the continuous matrix and mass r s,
then lie in the G4.29 prior L¹ neighborhood whenever q is close enough.
Only continuity of the oracle curve at s is needed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling EvidenceBounds
open scoped Topology MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} {c C : ℝ}

/-- The prediction discrepancy vanishes on both laws, identically on the
oracle row. The fresh order and survivor cloud are fixed in the comparison. -/
theorem predictionMax_limit (S : AdaptiveRule M) (κ : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
    {H : ℝ} (hH : 0 ≤ H) {f : Point d → ℝ} (hf : BB f) :
    (∀ n, MemLp (S.predictionMax c C κ n H f) 2 (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => lpNorm (S.predictionMax c C κ n H f) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
  rcases hS with rfl | rfl
  · exact clippedPrediction_limit M hc hcC κ hH hf
  · have he n : (oracleRule M c C κ).predictionMax c C κ n H f = 0 := by
      funext ω
      exact le_antisymm ((oracleRule M c C κ).predictionMax_le c C κ n H f ω
        (fun _ _ => by simp [predictionGap,predict])) (predictionMax_nonneg ..)
    simp_rw [he]
    simp

theorem predictionGap_le_predictionMax (S : AdaptiveRule M) (c C κ : ℝ)
    {H : ℝ} {n k : ℕ} (hk : k ≤ completed n H) (f : Point d → ℝ)
    (ω : Noise M.toSamplerData n) :
    S.predictionGap c C κ n k f ω ≤ S.predictionMax c C κ n H f ω :=
  Finset.le_sup'_of_le _ (Finset.mem_univ (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (completed n H+1))) le_rfl

variable (M)

theorem oracleFit_mem_interval (κ : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    {H s : ℝ} (hs : s ∈ Icc 0 H) :
    oracleFit M c C κ s ∈ covarianceInterval d (Real.exp (-2*H/d)*c) C := by
  obtain ⟨hl,hu⟩ := oracleFit_bounds M hcC κ s
  refine ⟨le_trans ?_ hl,hu.trans ?_⟩
  · exact smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by linarith [hs.2]) (Nat.cast_nonneg d))) hc.le) zero_le_one
  · exact smul_le_smul_of_nonneg_right (mul_le_of_le_one_left (hc.le.trans hcC)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [hs.1])
        (Nat.cast_nonneg d)))) zero_le_one

private theorem left_grid_tendsto {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n => (completed n s:ℝ)/population n) atTop (𝓝 s) := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n => s - 1/population n) atTop (𝓝 s) := by
    simpa using (Tendsto.const_div_atTop hN (1:ℝ)).const_sub s
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro n
    have hn : 0 < population n := by unfold population; positivity
    dsimp only
    rw [sub_div' hn.ne', div_le_div_iff_of_pos_right hn, mul_comm s]
    exact sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
  · exact fun n => (survivor_grid_mem hs (le_refl (completed n s))).2

private theorem localWord_of_close {P : Type} (W : WalkFamily M P)
    {p p' : P} (a b : Icc (0:ℝ) 1) {f : Point d → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) {ε : ℝ}
    (hclose : W.Close p p' (ε^2)) (hd : (2:ℝ)^(M.T+1) * |a.val - b.val| < ε^2) :
    let g := fun t q => cutTest M q (refreshProduct M (W.schedule t).moves q f)
    ∃ z : W.LocalIndex (fun _ : Fin 1 => f) 0 ε,
      (fun x => g p a x - g p' b x) = W.localTest (fun _ : Fin 1 => f) z := by
  intro g
  let z : WalkOrbitIndex P 1 1 := ⟨0,[(p,.inflow a)],le_rfl⟩
  let z' : WalkOrbitIndex P 1 1 := ⟨0,[(p',.inflow b)],le_rfl⟩
  refine ⟨⟨(z,z'),?_⟩,rfl⟩
  change (∫ x, |g p a x - g p' b x| ∂M.prior) < 2*ε^2
  let R := W.schedule p'
  have hi (t : Icc (0:ℝ) 1) : Integrable (g p' t) M.prior := by
    obtain ⟨hm,hb'⟩ := refreshWordTest_measurable_bound M R.moves R.markov_moves hf hb [.inflow t]
    exact .of_bound hm.aestronglyMeasurable _ (ae_of_all _ hb')
  have hmass : (∫ x, |g p' a x - g p' b x| ∂M.prior) < ε^2 := by
    have h := R.integral_abs_wordLetter_param_sub_le (R.invariant_moves (W.reversible p'))
      true a b hf hb
    exact h.trans_lt ((mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
      (abs_nonneg _)).trans_lt hd)
  have hwalk (x) : |g p a x - g p' a x| ≤ ε^2 := by
    obtain ⟨c,hc,h⟩ := hclose
    by_cases hx : M.mass x < a.val
    · simpa [g,cutTest,hx] using (h a f hf hb x).trans hc.le
    · simp [g,cutTest,hx,sq_nonneg]
  have hi' : Integrable (fun x => |g p' a x - g p' b x|) M.prior := ((hi a).sub (hi b)).abs
  apply lt_of_le_of_lt (b := ∫ x, ε^2 + |g p' a x - g p' b x| ∂M.prior)
  · apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      ((integrable_const (ε^2)).add hi')
    exact ae_of_all _ fun x => (abs_sub_le _ (g p' a x) _).trans (add_le_add (hwalk x) le_rfl)
  · rw [integral_add (integrable_const (ε^2)) hi',integral_const,probReal_univ,one_smul,two_mul]
    exact add_lt_add_right hmass _

/-- A mass radius chosen before the run and a deterministic row threshold
suffice. The strict inequality defines a measurable local class even with
ties at the realized cut. -/
theorem localWord_oracle (κ : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    {H s : ℝ} (hs : s ∈ Ioo 0 H) {f : Point d → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    let W := clippedFamily M hc hcC (hs.1.trans hs.2).le
    let g := fun u q => cutTest M q (refreshProduct M (gaussianSchedule M (oracleFit M c C κ u)).moves q f)
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ q ∈ Icc (0:ℝ) 1, |q - r s| < δ →
      ∃ z : W.LocalIndex (fun _ : Fin 1 => f) 0 ε,
      (fun x => g ((completed n s:ℝ)/population n) q x - g s (r s) x) =
        W.localTest (fun _ : Fin 1 => f) z := by
  intro W g
  let D : ℝ := 2^(M.T+1)
  have hD : 0 < D := by unfold D; positivity
  let u n := (completed n s:ℝ)/population n
  let B := oracleFit M c C κ
  let m := Real.exp (-2*H/d)*c
  have hH := (hs.1.trans hs.2).le
  obtain ⟨K,_,hprod⟩ := gaussianProduct_lipschitz M (mul_pos (Real.exp_pos (-2*H/d)) hc) (bandLower_le hc hcC hH)
  have hu : Tendsto (fun n => B (u n)) atTop (𝓝 (B s)) :=
    (continuous_oracleFit M c C κ).continuousAt.tendsto.comp (left_grid_tendsto hs.1.le)
  have hv : Tendsto (fun n => K * ‖B (u n) - B s‖) atTop (𝓝 0) := by
    simpa using ((hu.sub_const (B s)).norm.const_mul K)
  refine ⟨ε^2/D,by positivity,?_⟩
  filter_upwards [hv.eventually_lt_const (by positivity : 0 < ε^2)] with n hn
  intro q hq hd
  have hu' : u n ∈ Icc 0 H := ⟨(survivor_grid_mem hs.1.le (le_refl (completed n s))).1,
    (survivor_grid_mem hs.1.le (le_refl (completed n s))).2.trans hs.2.le⟩
  let p : covarianceInterval d m C := ⟨B (u n),oracleFit_mem_interval M κ hc hcC hu'⟩
  let p' : covarianceInterval d m C := ⟨B s,oracleFit_mem_interval M κ hc hcC (Ioo_subset_Icc_self hs)⟩
  let a : Icc (0:ℝ) 1 := ⟨q,hq⟩
  let b : Icc (0:ℝ) 1 := ⟨r s,(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le)⟩
  have hclose : W.Close p p' (ε^2) := by
    refine ⟨K * ‖B (u n) - B s‖,hn,?_⟩
    exact hprod p.val p.property p'.val p'.property
  exact localWord_of_close M W (p := p) (p' := p') a b hf hb (ε := ε) hclose ((lt_div_iff₀' hD).mp hd)

end ParticleReview.AdaptiveRule
