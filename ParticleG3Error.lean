module

public import ParticleG3Slot
import all SimplexL2

/-! # Fitted means in products of two family scores -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem g3Small_liveMean (hrev : S.Reversible) {t H C : ℝ} {f : Point d → ℝ}
    (ht : 0 ≤ t) (hH : t ≤ H) (hf : Measurable f) (bf : ∀ x, |f x| ≤ C) (A : ℝ) :
    FamilySmall M (fun n ω => A * supError t
      (fun ω s => S.liveMean n ω (completed n s) f - fluidLiveMean M s f) ω *
      familyEnvelope S H 2 n ω) := by
  let X n := supError t (fun ω s => S.liveMean n ω (completed n s) f - fluidLiveMean M s f)
  let Y := familyEnvelope S H 2
  let μ := runLaw M.toSamplerData
  let K := Real.exp (2*H*(2^(2*2:ℕ)-1))
  have hx : RowL2 M X := (liveMean_uniform S hrev ht hf bf).2
  have hm (n) : Measurable (Y n) :=
    (Finset.measurable_fun_sum _ fun a _ =>
      ((measurable_familyRecordCount S n _ a).mono
        ((completedFiltration M.toSamplerData n).le _) le_rfl).pow_const 2).div_const _
  have hy (n) : MemLp (Y n) 2 (μ n) :=
    (memLp_two_iff_integrable_sq (hm n).aestronglyMeasurable).mpr
      (familyRecordCount_average_pow S (ht.trans hH) 2 2 n).1
  have hb (n) : lpNorm (Y n) 2 (μ n) ≤ Real.sqrt K := by
    rw [Real.le_sqrt lpNorm_nonneg (Real.exp_pos _).le,lpNorm_two_sq_eq_integral_sq _ (hm n)]
    exact (familyRecordCount_average_pow S (ht.trans hH) 2 2 n).2
  refine ⟨fun n ω => |A| * (X n ω * Y n ω),
    fun n => ((hx.1 n).integrable_mul (hy n)).const_mul _,?_,?_⟩
  · have hl := (hx.2.mul_const (Real.sqrt K)).const_mul |A|
    rw [zero_mul,mul_zero] at hl
    refine squeeze_zero (fun n => integral_nonneg fun ω => mul_nonneg (abs_nonneg _)
      (mul_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _) (familyEnvelope_nonneg ..)))
      (fun n => ?_) hl
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((integral_mul_le_lpNorm_two (hx.1 n) (hy n)).trans
      (mul_le_mul_of_nonneg_left (hb n) lpNorm_nonneg)) (abs_nonneg _)
  · intro n ω
    change |A * X n ω * Y n ω| ≤ _
    rw [mul_assoc,abs_mul,abs_of_nonneg (mul_nonneg
      (show 0 ≤ X n ω from Real.iSup_nonneg fun _ => abs_nonneg _)
      (show 0 ≤ Y n ω from familyEnvelope_nonneg ..))]

end ParticleReview
