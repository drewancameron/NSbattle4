module

public import ParticleTimeDoubleLog
public import ParticleTimeHoldTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Comparing the two logarithmic assumptions -/

@[expose] public section
noncomputable section
open Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- Decay exponential in the square root of the log threshold
beats every inverse power of the log threshold. -/
theorem priorDoubleLogTail_of_priorLogSqrtTail (h : PriorLogSqrtTail M) :
    PriorDoubleLogTail M := by
  obtain ⟨b,hb,ht⟩ := h
  intro p hp
  have hs : Tendsto (fun z : ℝ => log (log z) / sqrt (log z)) atTop (𝓝 0) := by
    simpa only [sqrt_eq_rpow,Function.comp_def] using
      (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero.comp
        Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually ht,
    hs.eventually (gt_mem_nhds (div_pos hb hp))] with z hz ht' hsmall
  have hl := log_pos hz
  simp only [Function.comp_apply] at ht'
  rw [sq_sqrt hl.le,exp_log (zero_lt_one.trans hz)] at ht'
  refine ht'.trans ?_
  rw [Real.rpow_def_of_pos hl,one_div,← exp_neg,exp_le_exp,neg_mul,neg_le_neg_iff]
  exact (div_le_div_iff₀ (sqrt_pos_of_pos hl) hp).mp (le_of_lt hsmall)

end ParticleReview.Shrinking
