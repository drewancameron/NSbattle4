module

public import ParticleMeshFlow

/-! # Signs and terminal data of the mesh transform -/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (x : Point d) {a t s c : ℝ}

theorem meshLog_nonneg (J : ℕ) (ht : 0 ≤ t) (s : ℝ) :
    0 ≤ meshLog M x J t s := by
  exact log_nonneg (le_add_of_nonneg_right (mul_nonneg
    (sub_nonneg.mpr (one_le_exp_iff.mpr (mul_nonneg ht (exp_pos _).le))) (exp_pos _).le))

theorem meshImm_nonneg (ha : 0 ≤ a) (J : ℕ) (ht : 0 ≤ t) (hs : s ≤ J) :
    0 ≤ meshImm M x a J t s := by
  refine intervalIntegral.integral_nonneg_of_forall hs fun v => ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg ha (exp_pos _).le)
    (sub_nonneg.mpr (rareHolding_mem_Icc M v x).2)) (sub_nonneg.mpr
      (exp_le_one_iff.mpr (neg_nonpos.mpr (meshLog_nonneg M x J ht v))))

theorem meshCost_nonneg (ha : 0 ≤ a) (J : ℕ) (ht : 0 ≤ t) (hs : s ≤ J) (hc : 0 ≤ c) :
    0 ≤ meshCost M x a J t s c :=
  add_nonneg (meshImm_nonneg M x ha J ht hs) (mul_nonneg hc (meshLog_nonneg M x J ht s))

theorem meshLog_terminal (J : ℕ) (t : ℝ) :
    meshLog M x J t J = t * exp (-(J:ℝ)) := by
  rw [meshLog,intervalIntegral.integral_same,exp_zero,mul_one,add_sub_cancel,log_exp]

theorem meshImm_terminal (a : ℝ) (J : ℕ) (t : ℝ) :
    meshImm M x a J t J = 0 :=
  intervalIntegral.integral_same

theorem meshCost_terminal (a : ℝ) (J : ℕ) (t c : ℝ) :
    meshCost M x a J t J c = c * (t * exp (-(J:ℝ))) := by
  rw [meshCost,meshImm_terminal,meshLog_terminal,zero_add]

end ParticleReview.Shrinking
