module

public import ParticleModeratePeakBase
import all ParticleLateSmallNoiseRank

/-! # A second moment at the population mesh

Positivity of the dead contribution gives one live-count majorant on
each fixed prefix. The underlying discounted majorant works on the whole
row. Both comparisons count every label, including exact copies. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} {a : ℝ}

/-- A common square-integrable majorant for all completed rank totals,
scaled by the population. -/
theorem meshTotal_majorant (M : Model d) (ha : 0 ≤ a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, a ≤ population n →
      ∃ U : Noise M.toSamplerData n → ℝ, MemLp U 2 (runLaw M.toSamplerData n) ∧
        lpNorm U 2 (runLaw M.toSamplerData n) ≤ B ∧
        ∀ ω k, population n * gridTotal (.gaussian M)
          (rankMark M (a / population n)) n ω k ≤ U ω := by
  obtain ⟨D,hD,hd⟩ := gaussian_small_noise M
  obtain ⟨C,hC,hc⟩ := gaussian_rank_kernel M
  let b := a + (4 + C*a)
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨sqrt a + D*sqrt (a+1) + b,by positivity,?_⟩
  intro n hn
  let N := population n
  let R := sqrt N
  let g := rankMark M (a/N)
  let S := RefreshSchedule.gaussian M
  have hp : 0 < N := by unfold N population; positivity
  have hR : 0 < R := by unfold R; positivity
  have hR2 : R*R = N := Real.mul_self_sqrt hp.le
  have h : a/N ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hp).mpr hn⟩
  have hm := rankMark_measurable M (a/N)
  have hg := rankMark_bound M (a/N)
  have hs : ∀ x, a/N ≤ M.mass x → g x = 0 := fun _ hx => ite_eq_right hx.not_gt
  have hi := Peak.initial n h hm hg hs
  rw [integral_rankMark M h] at hi
  have ht := ((hi.add ((hd n 0 h).2 hm hg hs)).mul hR.le).add
    (L2Cap.const (runLaw M.toSamplerData n) hb)
  obtain ⟨U,hU,hu,hle⟩ := ht
  refine ⟨U,hU,hu.trans ?_,?_⟩
  · rw [← add_div,Real.sqrt_div ha,Real.sqrt_div (by positivity),mul_add,
      mul_div_cancel₀ _ hR.ne',mul_left_comm R D,mul_div_cancel₀ _ hR.ne']
  intro ω k
  apply le_trans _ (hle ω)
  have e := mul_le_mul_of_nonneg_left (rank_grid_le h hC (hc _ h) n k ω) hp.le
  have hi' := mul_le_mul_of_nonneg_left (le_abs_self (gridTotal S g n ω 0 - a/N)) hp.le
  have he := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (le_lateNoiseSup S hg n 0 k ω)) hR.le
  change N * gridTotal S g n ω k ≤ N * (gridTotal S g n ω 0 +
    lateNoise S g n 0 k ω / R + (4/N + C*(a/N))) at e
  have ee : N * (lateNoise S g n 0 k ω / R) = R * lateNoise S g n 0 k ω := by
    rw [← hR2,mul_assoc,mul_div_cancel₀ _ hR.ne']
  rw [mul_add,mul_add,ee,mul_add,mul_div_cancel₀ _ hp.ne',mul_left_comm N C,
    mul_div_cancel₀ _ hp.ne'] at e
  rw [mul_sub,mul_div_cancel₀ _ hp.ne'] at hi'
  change _ ≤ R * (R * |gridTotal S g n ω 0 - a/N| + lateNoiseSup S g n 0 ω) + b
  rw [mul_add,← mul_assoc,hR2]
  unfold b
  linarith only [e,hi',he]

/-- The number of live labels in the strict cut has a bounded second
moment uniformly through an arbitrary fixed horizon. -/
theorem meshCount_majorant (M : Model d) (ha : 0 ≤ a) (J : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, a ≤ population n →
      ∃ U : Noise M.toSamplerData n → ℝ, MemLp U 2 (runLaw M.toSamplerData n) ∧
        lpNorm U 2 (runLaw M.toSamplerData n) ≤ B ∧
        ∀ ω k, k ≤ completed n J → population n * (RefreshSchedule.gaussian M).liveMean
          n ω k (rankMark M (a / population n)) ≤ U ω := by
  obtain ⟨B,hB,h⟩ := meshTotal_majorant M ha
  refine ⟨exp J * B,by positivity,?_⟩
  intro n hn
  obtain ⟨U,hU,hu,hle⟩ := h n hn
  refine ⟨exp (J:ℝ) • U,hU.const_smul _,?_,?_⟩
  · rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left hu (exp_pos _).le
  intro ω k hk
  have hp : 0 < population n := by unfold population; positivity
  have hv : exp (-(J:ℝ)) ≤ remainingWeight n k := by
    rw [← remainingWeight_integer n J]
    exact Small.weight_anti n hk
  have hl : 0 ≤ (RefreshSchedule.gaussian M).liveMean n ω k (rankMark M (a/population n)) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => rankMark_nonneg ..) hp.le
  rw [Pi.smul_apply,smul_eq_mul,← inv_mul_le_iff₀ (exp_pos _),← Real.exp_neg,
    mul_left_comm]
  apply le_trans _ (hle ω k)
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hv hl).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ =>
      mul_nonneg (eventWeight_succ_pos ..).le (rankMark_nonneg ..)))) hp.le

end ParticleReview.Shrinking
