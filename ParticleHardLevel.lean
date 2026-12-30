module

public import ParticleHardAnnulus
public import ParticleGateRaw

/-! # Level sets of a hard ellipsoid

The level is homogeneous, and changes by at most eight times the
parameter distance on the square of possible displacements. Although
the estimate works on the whole parameter cube, for realized covariance
shapes the open ellipsoid already lies in the displacement square. -/

@[expose] public section
noncomputable section
open Set
namespace ParticleReview.Hard

def level (p : Gate.Shape) (x : ℝ × ℝ) : ℝ :=
  2 * Gate.form p x.1 x.2 - (x.1 ^ 2 + x.2 ^ 2)

theorem continuous_joint_level :
    Continuous (fun q : Gate.Shape × ℝ × ℝ => level q.1 q.2) := by
  unfold level Gate.form
  fun_prop

theorem continuous_level (p : Gate.Shape) : Continuous (level p) :=
  continuous_joint_level.comp (continuous_const.prodMk continuous_id)

theorem level_neg (p : Gate.Shape) (x : ℝ × ℝ) : level p (-x) = level p x := by
  simp only [level,Gate.form,Prod.fst_neg,Prod.snd_neg]
  ring

theorem level_smul (p : Gate.Shape) (t : ℝ) (x : ℝ × ℝ) :
    level p (t • x) = t^2 * level p x := by
  simp only [level,Gate.form,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem level_lip (p q : Gate.Shape) {x : ℝ × ℝ} (hx : x ∈ box) :
    |level p x - level q x| ≤ 8 * dist p q := by
  have hs {a : ℝ} (hl : -1 ≤ a) (hu : a ≤ 1) : a ^ 2 ≤ 1 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  have h : x.1 ^ 2 + x.2 ^ 2 ≤ 2 := by
    linarith only [hs hx.1.1 hx.2.1,hs hx.1.2 hx.2.2]
  rw [level,level,sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_two]
  linarith only [Gate.form_lip p q x.1 x.2,
    mul_le_mul_of_nonneg_left h (dist_nonneg (x := p) (y := q))]

private theorem mem_box_of_sq {x : ℝ × ℝ} (h : x.1 ^ 2 + x.2 ^ 2 < 1) : x ∈ box := by
  have hu : -1 ≤ x.1 ∧ x.1 ≤ 1 := by
    constructor <;> linarith only [h,sq_nonneg x.2,sq_nonneg (x.1 + 1),sq_nonneg (x.1 - 1)]
  have hv : -1 ≤ x.2 ∧ x.2 ≤ 1 := by
    constructor <;> linarith only [h,sq_nonneg x.1,sq_nonneg (x.2 + 1),sq_nonneg (x.2 - 1)]
  exact ⟨⟨hu.1,hv.1⟩,⟨hu.2,hv.2⟩⟩

variable {m : Fin 5 → ℝ} {τ : ℝ} {x : ℝ × ℝ}

theorem level_box (hm : Gate.Valid m) (hτ : 0 < τ)
    (h : level (Gate.shape hτ m) x < 1) : x ∈ box := by
  apply mem_box_of_sq
  unfold level at h
  linarith only [h,(hm.spectral hτ x.1 x.2).1]

theorem raw_level_box (hm : Gate.Valid m)
    (h : level (Gate.rawShape m) x < 1) : x ∈ box := by
  apply mem_box_of_sq
  unfold level at h
  linarith only [h,(hm.raw_spectral x.1 x.2).1]

end ParticleReview.Hard
