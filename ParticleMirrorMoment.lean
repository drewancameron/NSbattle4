module

public import ParticleMirrorPairs

/-! # Two products on the same reflection pairs

A positive sign gives the response square and a negative sign gives
the product across one constrained move. The variable l is the last
time at which a pair contributes, truncated below by s. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview

def mirrorMoment (b s l q : ℝ) :=
  exp (b-s) + exp (2*(b-s))/2 *
    (q * (1 - exp (-5*(l-s)))/5 - (1 - exp (-(l-s))))

variable {b s l : ℝ}

private theorem normalize_correction (b s l q : ℝ) :
    (r b * exp (b-s)^2 +
     (q * exp (b+s)^2 * ((r s ^ 5 - r l ^ 5)/5) -
      (r s - r l) * exp (b-s)^2)/2) / r s = mirrorMoment b s l q := by
  have he : r b * exp (b-s)^2 = r s * exp (b-s) := by
    simp only [r,sq,← exp_add]
    ring_nf
  have hl : r l = r s * exp (-(l-s)) := by
    simp only [r,← exp_add]
    ring_nf
  have hh : exp (b+s)^2 * r s ^ 5 = r s * exp (2*(b-s)) := by
    simp only [r,← exp_nat_mul,← exp_add]
    push_cast
    ring_nf
  have hd : exp (b+s)^2 * r l ^ 5 = r s * exp (2*(b-s)) * exp (-5*(l-s)) := by
    simp only [r,← exp_nat_mul,← exp_add]
    push_cast
    ring_nf
  have hp : exp (b-s)^2 = exp (2*(b-s)) := by rw [two_mul,exp_add,sq]
  rw [div_eq_iff (show r s ≠ 0 from (exp_pos _).ne'),he]
  calc
    _ = r s * exp (b-s) +
        (q * (exp (b+s)^2 * r s ^ 5 - exp (b+s)^2 * r l ^ 5)/5 -
        (r s - r l) * exp (b-s)^2)/2 := by ring
    _ = _ := by rw [hh,hd,hp,hl,mirrorMoment]; ring

private theorem mirror_correction (q : ℝ) (hsl : s ≤ l)
    (h : mirrorBand b s = Ioo (r l) (r s)) :
    (r b * exp (b-s)^2 + ∫ y in mirrorBand b s,
      (q * exp (b+s)^2 * y^4 - exp (b-s)^2)/2) / r s = mirrorMoment b s l q := by
  have hr : r l ≤ r s := exp_le_exp.mpr (neg_le_neg hsl)
  have hi : IntervalIntegrable (fun y : ℝ => q * exp (b+s)^2 * y^4) volume (r l) (r s) :=
    (by fun_prop : Continuous (fun y : ℝ => q * exp (b+s)^2 * y^4)).intervalIntegrable ..
  rw [h,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_div,intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_const_mul,integral_pow,intervalIntegral.integral_const,smul_eq_mul]
  norm_num
  exact normalize_correction b s l q

theorem mirror_square (hs : 0 ≤ s) (hsb : s ≤ b) (hsl : s ≤ l)
    (h : mirrorBand b s = Ioo (r l) (r s)) :
    (∫ z in Ioo (0:ℝ) 1, mirrorOrbit b s z ^ 2) / r s = mirrorMoment b s l 1 := by
  have hi := mirror_integral (fun x _ => x^2) (continuous_fst.pow 2) (by norm_num) hs hsb
  dsimp only at hi
  rw [hi,← mirror_correction _ hsl h]
  congr 2
  apply setIntegral_congr_fun (show MeasurableSet (mirrorBand b s) from measurableSet_Ioo)
  intro y hy
  simp only [mirrorLoss,ite_eq_left hy.2]
  ring

theorem mirror_product (hs : 0 ≤ s) (hsb : s ≤ b) (hsl : s ≤ l)
    (h : mirrorBand b s = Ioo (r l) (r s)) :
    (∫ z in Ioo (0:ℝ) 1, mirrorOrbit b s z * mirrorStep b s z) / r s =
      mirrorMoment b s l (-1) := by
  have hi := mirror_integral (fun x y => x*y) (continuous_fst.mul continuous_snd)
    (by norm_num) hs hsb
  dsimp only at hi
  rw [hi,← mirror_correction _ hsl h,sq]
  congr 2
  apply setIntegral_congr_fun (show MeasurableSet (mirrorBand b s) from measurableSet_Ioo)
  intro y hy
  simp only [mirrorLoss,ite_eq_left hy.2]
  ring

end ParticleReview
