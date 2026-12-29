module

public import ParticleMirrorVariance
public import ParticleMirrorRight
import all ParticleMirrorRight

/-! # The physical parent-child product on either side of log 2

The two orientations of an ordered pair both contribute. The split
density includes the portion where the attempted reflection is rejected. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview

variable {d : ℕ} (M : Model d) {s b l : ℝ}

def mirrorSplitDensity (b s : ℝ) :=
  let W := refreshBackward M (mirrorSchedule M).moves s b (cutTest M (r b) (fun _ => 1))
  splitProduct (mirrorSchedule M) s W W

theorem mirrorSplitDensity_eq (hT : M.T = 1) (hs : 0 ≤ s) (hsb : s ≤ b) (hsl : s ≤ l)
    (h : mirrorBand b s = Ioo (r l) (r s)) :
    mirrorSplitDensity M b s = 2 * mirrorMoment b s l (-1) := by
  have hf : Measurable (mirrorOrbit b s) :=
    (measurable_mirrorOrbit b).comp (measurable_const.prodMk measurable_id)
  have hg : Measurable (mirrorStep b s) :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (Measurable.ite (measurableSet_lt measurable_mirrorRank measurable_const)
        (hf.comp measurable_mirrorRank) hf) measurable_const
  have hw := funext (mirrorBackward M hT hs hsb)
  dsimp only [mirrorSplitDensity,splitProduct]
  rw [hw,← two_mul,← mirror_product hs hsb hsl h,fluidLiveMean,← M.map_mass,
    integral_map M.measurable_mass.aemeasurable (show Measurable (fun z => mirrorOrbit b s z * mirrorStep b s z) from hf.mul hg).aestronglyMeasurable]
  congr 2
  apply integral_congr_ae
  filter_upwards with x
  rw [cutTest,mirrorProduct M hT _ _ hf (mirrorOrbit_abs b s)]
  unfold mirrorStep
  split_ifs <;> simp

theorem mirrorSplitDensity_left (hT : M.T = 1) (hs : 0 ≤ s) (hsb : s ≤ b)
    (hB : b ≤ log 2) : mirrorSplitDensity M b s = mirrorDensity (b-s) := by
  rw [mirrorSplitDensity_eq M hT hs hsb hsb (mirrorBand_left hB s), mirror_product_left]

theorem mirrorExit_rank (hb : log 2 ≤ b) : r (mirrorExit b) = 1 - r b := by
  have h : r b ≤ 1/2 := by
    have hh := exp_le_exp.mpr (neg_le_neg hb)
    rw [exp_neg (log 2),exp_log (by norm_num : (0:ℝ) < 2),← one_div] at hh
    exact hh
  rw [r,mirrorExit,neg_neg,exp_log (show 0 < 1 - exp (-b) from by change 0 < 1 - r b; linarith)]
  rfl

theorem mirrorExit_mem (hb : log 2 ≤ b) : mirrorExit b ∈ Icc 0 b := by
  have h := mirrorExit_rank hb
  have hr : r b ≤ 1/2 := by
    have hh := exp_le_exp.mpr (neg_le_neg hb)
    rw [exp_neg (log 2),exp_log (by norm_num : (0:ℝ) < 2),← one_div] at hh
    exact hh
  have hp : 0 ≤ r b := (exp_pos _).le
  have hl : exp (-mirrorExit b) ≤ 1 := by change r (mirrorExit b) ≤ 1; linarith
  have hu : exp (-b) ≤ exp (-mirrorExit b) := by change r b ≤ r (mirrorExit b); linarith
  exact ⟨neg_nonpos.mp (exp_le_one_iff.mp hl),neg_le_neg_iff.mp (exp_le_exp.mp hu)⟩

theorem mirrorBand_right (hb : log 2 ≤ b) (s : ℝ) :
    mirrorBand b s = Ioo (r (mirrorExit b)) (r s) := by
  have he : r b ≤ r (mirrorExit b) := exp_le_exp.mpr (neg_le_neg (mirrorExit_mem hb).2)
  rw [mirrorBand,← mirrorExit_rank hb,max_eq_right he]

private theorem product_right (he : r l = 1 - r b) (s : ℝ) :
    2 * mirrorMoment b s l (-1) = mirrorRightDensity b l s := by
  have heq : exp s = exp (-(b-s)) + exp (-(l-s)) := by
    have ht (u : ℝ) : exp (-(u-s)) = exp s * r u := by
      rw [r,← exp_add]; ring_nf
    rw [ht,ht,he]
    ring
  have hh : exp (2*(b-s)) * exp (-(b-s)) = exp (b-s) := by
    rw [← exp_add]; ring_nf
  rw [mirrorMoment,mirrorRightDensity,pair_integral,heq]
  linear_combination -2 * hh

theorem mirrorSplitDensity_right (hT : M.T = 1) (hb : log 2 ≤ b)
    (hs : 0 ≤ s) (he : s ≤ mirrorExit b) :
    mirrorSplitDensity M b s = mirrorRightDensity b (mirrorExit b) s := by
  rw [mirrorSplitDensity_eq M hT hs (he.trans (mirrorExit_mem hb).2) he (mirrorBand_right hb s)]
  exact product_right (mirrorExit_rank hb) s

theorem mirrorSplitDensity_copy (hT : M.T = 1) (hb : log 2 ≤ b)
    (he : mirrorExit b ≤ s) (hsb : s ≤ b) :
    mirrorSplitDensity M b s = 2 * exp (b-s) := by
  have h : mirrorBand b s = Ioo (r s) (r s) := by
    rw [mirrorBand_right hb,Ioo_eq_empty_of_le
      (show r s ≤ r (mirrorExit b) from exp_le_exp.mpr (neg_le_neg he)),Ioo_self]
  rw [mirrorSplitDensity_eq M hT ((mirrorExit_mem hb).1.trans he) hsb le_rfl h]
  simp [mirrorMoment]

end ParticleReview
