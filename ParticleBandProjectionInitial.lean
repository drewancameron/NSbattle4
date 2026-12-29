module

public import ParticleBandProjection

/-! # Initial strict-cut projection

Keep the exact product correction to the variance of a single centered
initial draw and a first absolute moment of order the unscaled rank.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d m : ℕ} (M : Model d) (u w : Fin m → ℝ)

def bandProjectedInitial (a : ℝ) (y : Point d) :=
  ∑ i, w i * (rankMark M (u i * a) y - u i * a)

theorem bandProjectedInitial_measurable (a : ℝ) :
    Measurable (bandProjectedInitial M u w a) :=
  Finset.measurable_fun_sum _ fun _ _ => ((rankMark_measurable M _).sub_const _).const_mul _

private theorem mark_int (z : ℝ) : Integrable (rankMark M z) M.prior :=
  .of_bound (rankMark_measurable M z).aestronglyMeasurable 1 (ae_of_all _ (rankMark_bound M z))

variable {a : ℝ} (hu : ∀ i, u i ∈ Ioc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1)
include hu ha

private theorem cut_mem (i : Fin m) : u i * a ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (hu i).1.le ha.1,(mul_le_of_le_one_right (hu i).1.le ha.2).trans (hu i).2⟩

theorem bandProjectedInitial_bound (y : Point d) :
    |bandProjectedInitial M u w a y| ≤ 2 * ∑ i, |w i| := by
  rw [bandProjectedInitial,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,mul_comm 2]
  refine mul_le_mul_of_nonneg_left ((abs_sub ..).trans ?_) (abs_nonneg _)
  rw [abs_of_nonneg (cut_mem u hu ha i).1]
  exact (add_le_add (rankMark_bound M _ _) (cut_mem u hu ha i).2).trans_eq (by norm_num)

theorem bandProjectedInitial_zero :
    (∫ y, bandProjectedInitial M u w a y ∂M.prior) = 0 := by
  unfold bandProjectedInitial
  have hi i (_ : i ∈ Finset.univ) :
      Integrable (fun y => w i * (rankMark M (u i * a) y - u i * a)) M.prior :=
    ((mark_int M (u i * a)).sub (integrable_const (u i * a))).const_mul (w i)
  rw [integral_finsetSum _ hi]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul,integral_sub (mark_int M _) (integrable_const _),
    integral_rankMark M (cut_mem u hu ha i)]
  simp

theorem bandProjectedInitial_abs :
    (∫ y, |bandProjectedInitial M u w a y| ∂M.prior) ≤ 2 * (∑ i, |w i|) * a := by
  let g i y := |w i| * (rankMark M (u i * a) y + u i * a)
  have hi i (_ : i ∈ Finset.univ) : Integrable (g i) M.prior :=
    ((mark_int M (u i * a)).add (integrable_const (u i * a))).const_mul _
  calc
    _ ≤ ∫ y, ∑ i, g i y ∂M.prior := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        (integrable_finsetSum _ hi) (ae_of_all _ fun y => ?_)
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_sub ..).trans ?_) (abs_nonneg _)
      have h : 0 ≤ rankMark M (u i * a) y := by unfold rankMark cutTest; split <;> simp
      rw [abs_of_nonneg h,abs_of_nonneg (cut_mem u hu ha i).1]
    _ ≤ _ := by
      rw [integral_finsetSum _ hi,Finset.mul_sum,Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      unfold g
      rw [integral_const_mul,integral_add (mark_int M _) (integrable_const _),
        integral_rankMark M (cut_mem u hu ha i),integral_const,probReal_univ,one_smul]
      have h := mul_le_of_le_one_left ha.1 (hu i).2
      nlinarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (w i))]

theorem bandProjectedInitial_sq :
    (∫ y, (bandProjectedInitial M u w a y)^2 ∂M.prior) =
      bandProjectedVar u w * a - ((∑ i, w i * u i) * a)^2 := by
  let f i := rankMark M (u i * a)
  let F y := ∑ i, w i * f i y
  let b := (∑ i, w i * u i) * a
  have hi i (_ : i ∈ Finset.univ) : Integrable (fun y => w i * f i y) M.prior :=
    (mark_int M _).const_mul _
  have hiF : Integrable F M.prior := integrable_finsetSum _ hi
  have hF : (∫ y, F y ∂M.prior) = b := by
    unfold F b
    rw [integral_finsetSum _ hi, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_rankMark M (cut_mem u hu ha i),mul_assoc]
  let g i j y := w i * w j * rankMark M (min (u i) (u j) * a) y
  have hg i j : Integrable (g i j) M.prior := (mark_int M _).const_mul _
  have hFF (y) : F y ^ 2 = ∑ i, ∑ j, g i j y := by
    unfold F
    rw [sq,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [g, f, min_mul_of_nonneg _ _ ha.1, rankMark, cutTest, lt_min_iff]
    by_cases h : M.mass y < u i * a <;> by_cases h' : M.mass y < u j * a <;> simp [h,h']
  have hG : (∫ y, ∑ i, ∑ j, g i j y ∂M.prior) = bandProjectedVar u w * a := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hg i j,
      bandProjectedVar, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hg i j,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hm : min (u i) (u j) * a ∈ Icc (0:ℝ) 1 := by
      rw [min_mul_of_nonneg _ _ ha.1]
      exact ⟨le_min (cut_mem u hu ha i).1 (cut_mem u hu ha j).1,
        (min_le_left _ _).trans (cut_mem u hu ha i).2⟩
    unfold g
    rw [integral_const_mul,integral_rankMark M hm,mul_assoc _ (min _ _) a]
  have he (y) : bandProjectedInitial M u w a y ^ 2 =
      ((∑ i, ∑ j, g i j y) - 2*b * F y) + b^2 := by
    have h : bandProjectedInitial M u w a y = F y - b := by
      simp only [bandProjectedInitial,F,b,f,mul_sub,Finset.sum_sub_distrib,
        Finset.sum_mul,mul_assoc]
    rw [h,← hFF]
    ring
  have iG := integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => hg i j
  simp_rw [he]
  have iH : Integrable (fun y => (∑ i, ∑ j, g i j y) - 2*b * F y) M.prior :=
    iG.sub (hiF.const_mul _)
  rw [integral_add iH (integrable_const _),
    integral_sub iG (hiF.const_mul _),integral_const_mul,hG,hF,
    integral_const,probReal_univ,one_smul]
  change _ = _ - b ^ 2
  ring

end ParticleReview.Shrinking
