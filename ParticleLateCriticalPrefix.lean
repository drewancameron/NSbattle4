module

public import ParticleLateRate
public import RefreshMovingModulus
import FluidTrim

/-! # Small total errors on shrinking inner cuts, through a fixed horizon

Before the maximum enters the cut, all deleted marks are zero. The
discounted historical record is then the exact total. After entry the
strict unit record is at least one, far above its deterministic centre.
A pair of depth-one record moduli covers both cases on every stream.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
    {f : Point d → ℝ} {a b H t ε : ℝ} {n i : ℕ}

private theorem inner_cut (hf : ∀ x, a ≤ M.mass x → f x = 0) (ha : a ≤ b) :
    cutTest M b f = f := by
  funext x
  unfold cutTest
  split
  · rfl
  · exact (hf x (ha.trans (le_of_not_gt ‹_›))).symm

private theorem inner_mean (hf : ∀ x, a ≤ M.mass x → f x = 0) (ha : a ≤ r t) :
    fluidRecordMean M t f = (∫ x, f x ∂M.prior) / r t := by
  have he := fluidRecordMean_cutTest M t f
  rw [fluidLiveMean,inner_cut hf ha] at he
  exact he

private theorem inner_total (bf : ∀ x, |f x| ≤ 1) (hf : ∀ x, a ≤ M.mass x → f x = 0)
    (ha : a ∈ Icc (0:ℝ) 1) (ω : Noise M.toSamplerData n)
    (hb : a ≤ r (i / population n) / 2) :
    Real.sqrt (population n) * |gridTotal S f n ω i - ∫ x, f x ∂M.prior| ≤
      |S.centeredRecord n ω (i / population n) f| +
      4 * |S.centeredRecord n ω (i / population n) (rankMark M a)| := by
  let u := (i:ℝ) / population n
  let R := Real.sqrt (population n)
  have hN : 0 < population n := by unfold population; positivity
  have hr : 0 < r u := Real.exp_pos _
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hu : 0 ≤ u := by unfold u; positivity
  have ha' : a ≤ r u := hb.trans (half_le_self hr.le)
  rcases le_or_gt a (S.currentMass n ω i) with h|h
  · have hz (j) (hj : j ∈ Finset.range i) : f (S.deleted n ω (j+1)) = 0 := by
      rw [hf _ (by rw [S.mass_deleted_succ]
                   exact h.trans (S.antitone_currentMass n ω (Finset.mem_range.mp hj).le))]
    have he : S.recordAt n ω u f = S.liveMean n ω i f := by
      simp only [u,RefreshSchedule.recordAt,completed_grid,mul_div_cancel₀ _ hN.ne',
        sub_self,ite_true,S.recordMean_eq_liveMean_add_deleted,Finset.sum_eq_zero hz,
        zero_div,add_zero]
    have hw : gridTotal S f n ω i = r u * S.liveMean n ω i f := by
      have hv : remainingWeight n i = r u := by
        rw [remainingWeight,r,neg_div]; rfl
      rw [gridTotal,Finset.sum_eq_zero (fun j hj => by rw [hz _ hj,mul_zero]),zero_add,hv]
    apply le_add_of_le_of_nonneg _ (by positivity)
    change R * _ ≤ |R * (S.recordAt n ω u f - fluidRecordMean M u f)|
    rw [he,inner_mean hf ha',hw,abs_mul,abs_of_nonneg hR]
    have hu' : r u ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
    apply mul_le_mul_of_nonneg_left _ hR
    rw [show r u * S.liveMean n ω i f - (∫ x, f x ∂M.prior) =
      r u * (S.liveMean n ω i f - (∫ x, f x ∂M.prior) / r u) by
        rw [mul_sub,mul_div_cancel₀ _ hr.ne'],abs_mul,abs_of_pos hr]
    exact mul_le_of_le_one_left (abs_nonneg _) hu'
  · have he : 1 ≤ S.recordAt n ω u (rankMark M a) :=
      (S.one_le_recordAt_strictCut_iff n ω hu a).mpr (by simpa only [u,completed_grid] using h)
    have hm : fluidRecordMean M u (rankMark M a) ≤ 1/2 := by
      rw [inner_mean (M := M) (f := rankMark M a) (a := a) (fun _ hx => ite_eq_right hx.not_gt) ha',
        integral_rankMark M ha,div_le_iff₀ hr]
      exact hb.trans_eq (by ring)
    have hm' : |∫ x, f x ∂M.prior| ≤ 1 := by
      simpa using norm_integral_le_of_norm_le_const (μ := M.prior) (f := f) (ae_of_all _ bf)
    apply le_add_of_nonneg_of_le (abs_nonneg _) _
    refine (mul_le_mul_of_nonneg_left ((abs_sub ..).trans
      (add_le_add (abs_gridTotal S bf n ω i) hm')) hR).trans ?_
    change R * (1+1) ≤ 4 * |R * (S.recordAt n ω u (rankMark M a) - _)|
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 4))
    linarith only [mul_le_mul_of_nonneg_left he hR,mul_le_mul_of_nonneg_left hm hR]

private theorem inner_modulus (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    (hs : ∀ x, a ≤ M.mass x → f x = 0) (ha : a ∈ Icc (0:ℝ) 1) (hab : a < b)
    (ω : Noise M.toSamplerData n) (ht : t ∈ Icc 0 H) :
    |S.centeredRecord n ω t f| ≤ S.wordRecordModulus (fun _ : Fin 1 => f) 1 n H b ω := by
  have h0 : cutTest M 0 f = fun _ => 0 :=
    funext fun x => ite_eq_right (show 0 ≤ M.mass x from ENNReal.toReal_nonneg).not_gt
  have he : S.centeredRecord n ω t (fun _ => 0) = 0 := by
    simp [RefreshSchedule.centeredRecord,RefreshSchedule.recordAt,RefreshSchedule.recordMean,
      RefreshSchedule.liveMean,fluidRecordMean]
  have hd : dist a 0 < b := by rwa [Real.dist_eq,sub_zero,abs_of_nonneg ha.1]
  have h := S.dist_cutRecord_le_wordRecordModulus n hf bf ω ⟨t,ht⟩ ha
    ⟨le_rfl,zero_le_one⟩ hd
  simpa only [inner_cut hs le_rfl,h0,he,Real.dist_eq,sub_zero] using h

theorem inner_total_modulus (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    (hs : ∀ x, a ≤ M.mass x → f x = 0) (ha : a ∈ Icc (0:ℝ) 1)
    (hab : a < b) (h : 0 ≤ H) (hH : a ≤ r H / 2)
    (ω : Noise M.toSamplerData n) (hi : i ≤ completed n H) :
    Real.sqrt (population n) * |gridTotal S f n ω i - ∫ x, f x ∂M.prior| ≤
      S.wordRecordModulus (fun _ : Fin 1 => f) 1 n H b ω +
      4 * S.wordRecordModulus (fun _ : Fin 1 => rankMark M a) 1 n H b ω := by
  have hN : 0 < population n := by unfold population; positivity
  have ht : (i:ℝ) / population n ∈ Icc 0 H := by
    refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ hN,mul_comm]
    exact (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))
  have he : r H ≤ r (i / population n) := Real.exp_le_exp.mpr (neg_le_neg ht.2)
  exact (inner_total S bf hs ha ω (hH.trans (div_le_div_of_nonneg_right he zero_le_two))).trans (add_le_add
    (inner_modulus S hf bf hs ha hab ω ht) (mul_le_mul_of_nonneg_left
      (inner_modulus S (rankMark_measurable M a) (rankMark_bound M a)
        (fun _ hx => ite_eq_right hx.not_gt) ha hab ω ht) (by norm_num)))

end ParticleReview.Shrinking
