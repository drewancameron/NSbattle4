module

public import ParticleMirrorMoment
public import ParticleMirrorResponse
public import ParticleMirrorSigns
public import ParticleG4Unit

/-! # A reversible move strictly below the Poisson benchmark

The same lifted schedule works simultaneously for every level up
to and including log 2. The initial variance is the first term in the
sum. The argument uses the response square, independently of the
parent-child calculation. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview
variable {d : ℕ} (M : Model d) {b s : ℝ}

theorem mirrorBand_left (hB : b ≤ log 2) (s : ℝ) :
    mirrorBand b s = Ioo (r b) (r s) := by
  have h : 1/2 ≤ r b := by
    have hh := exp_le_exp.mpr (neg_le_neg hB)
    rwa [exp_neg,exp_log (by norm_num : (0:ℝ) < 2),← one_div] at hh
  rw [mirrorBand,max_eq_left (by linarith : 1 - r b ≤ r b)]

private theorem mirrorMoment_left (b s : ℝ) (q : ℝ) :
    mirrorMoment b s b q =
      3/2 * exp (b-s) + (q/10 - 1/2) * exp (2*(b-s)) -
      q/10 * exp (-3*(b-s)) := by
  have he : exp (2*(b-s)) * exp (-(b-s)) = exp (b-s) := by
    rw [← exp_add]; ring_nf
  have hf : exp (2*(b-s)) * exp (-5*(b-s)) = exp (-3*(b-s)) := by
    rw [← exp_add]; ring_nf
  unfold mirrorMoment
  linear_combination he / 2 - q * hf / 10

theorem mirrorScaleVar_eq (hT : M.T = 1) (hs : 0 ≤ s) (hsb : s ≤ b) (hB : b ≤ log 2) :
    scaleVar (fun _ => mirrorSchedule M) b s = mirrorD (b-s) := by
  rw [mirrorScaleVar M hT hs hsb,mirror_square hs hsb hsb (mirrorBand_left hB s),
    mirrorMoment_left,mirrorD]
  ring

theorem mirror_cutVariance (hT : M.T = 1) (hb : 0 ≤ b) (hB : b ≤ log 2) :
    cutVariance (mirrorSchedule M) b = mirrorD b + ∫ u in 0..b, mirrorD u := by
  unfold cutVariance
  rw [clockCovariance_eq _ (mirrorSchedule_reversible M) hb,
    scaleClockVariance,scaleVariance,mirrorScaleVar_eq M hT le_rfl hb hB,sub_zero]
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := b) mirrorD b
  rw [sub_self,sub_zero,intervalIntegral.integral_of_le hb,integral_Ioc_eq_integral_Ioo] at he
  rw [← he]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo
    (fun u hu => mirrorScaleVar_eq M hT hu.1.le hu.2.le hB)

theorem mirror_below (hT : M.T = 1) (hb : 0 < b) (hB : b ≤ log 2) :
    0 < cutVariance (mirrorSchedule M) b ∧ cutVariance (mirrorSchedule M) b < b := by
  rw [mirror_cutVariance M hT hb.le hB, mirrorVariance_eq]
  exact mirrorVariance_bounds hb hB

theorem mirror_log_two (hT : M.T = 1) :
    cutVariance (mirrorSchedule M) (log 2) = 151/120 - log 2 := by
  rw [mirror_cutVariance M hT (log_nonneg (by norm_num)) le_rfl,mirrorVariance_eq,
    mirrorVariance_log_two]

/-- One reversible schedule for the whole interval, with the physical
attempted rank specified at every start. -/
theorem reflection_below_poisson (hT : M.T = 1) :
    ∃ S : RefreshSchedule M, S.Reversible ∧
      (∀ i x, (S.kernel i x).map M.mass = Measure.dirac (mirrorRank (M.mass x))) ∧
      ∀ b ∈ Ioc (0:ℝ) (log 2), let f := cutTest M (r b) (fun _ => 1)
                               let V := refreshXiCov M S.moves b f b f
                               0 < V ∧ V = mirrorD b + (∫ u in 0..b, mirrorD u) ∧ V < b := by
  refine ⟨mirrorSchedule M,mirrorSchedule_reversible M,mirrorSchedule_map M,?_⟩
  intro t ht
  have hh := mirror_below M hT ht.1 ht.2
  exact ⟨hh.1,mirror_cutVariance M hT ht.1.le ht.2,hh.2⟩

theorem mirror_product_left (b s : ℝ) :
    2 * mirrorMoment b s b (-1) = mirrorDensity (b-s) := by
  rw [mirrorMoment_left,mirrorDensity_eq]
  ring

end ParticleReview
