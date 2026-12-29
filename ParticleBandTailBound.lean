module

public import ParticleBandTailRegion
public import ParticleBandTailScale
public import ParticleBandTailControl
import ParticleLateSmallNoise

/-! # From localized second moments to an unrestricted endpoint

For each fixed row the remaining assigned weight tends to zero.
Apply the probability estimate on one sufficiently large deterministic
window and pay half the threshold for its entire subsequent tail. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking.Small
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {n j k : ℕ}
    {a A B C D s ε η : ℝ} {E : Set (Noise M.toSamplerData n)}
    {f : Point d → ℝ}

private theorem band_truncate (bf : ∀ x, |f x| ≤ 1)
    (hE : (runLaw M.toSamplerData n).real Eᶜ ≤ 4*η) (hε : 0 < ε)
    (hv : ∀ K ≥ k, L2Cap (runLaw M.toSamplerData n)
      (E.indicator (lateGap S f n j K)) A)
    (hA : A ≤ η * (ε * sqrt (r s) / 2)) :
    (runLaw M.toSamplerData n).real {ω | ∃ i ≥ j, ε * bandWidth n s ≤
      |gridTotal S f n ω i - gridTotal S f n ω j|} ≤ 5*η := by
  have hN : 0 < population n := by unfold population; positivity
  have hw : 0 < r s := exp_pos _
  have hR := sqrt_pos.mpr hN
  let x := ε * sqrt (r s) / 2
  have hx : 0 < x := by unfold x; positivity
  have ht := ((remainingWeight_tendsto n).const_mul (2*1)).const_mul (sqrt (population n))
  rw [mul_zero,mul_zero] at ht
  obtain ⟨K,hK,hj,hsmall⟩ :=
    ((eventually_ge_atTop k).and ((eventually_ge_atTop j).and (ht.eventually_le_const hx))).exists
  have hp := (cap_exception (hv K hK) hx).trans ((div_le_iff₀ hx).mpr hA)
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    ((add_le_add hE hp).trans_eq (by ring)))
  rintro ω ⟨i,hi,hi'⟩
  by_cases hω : ω ∈ E
  · right
    change x ≤ E.indicator _ ω
    rw [indicator_of_mem hω]
    have hg := le_lateGap S bf ω (le_min hi hj) (min_le_right i K)
    rw [abs_mul,abs_of_pos hR] at hg
    have htail : sqrt (population n) *
        |gridTotal S f n ω i - gridTotal S f n ω (min i K)| ≤ x := by
      rcases le_total i K with h|h
      · simpa only [min_eq_left h,sub_self,abs_zero,mul_zero] using hx.le
      rw [min_eq_right h]
      exact (mul_le_mul_of_nonneg_left (gridTotal_tail S bf n ω h) hR.le).trans hsmall
    have htot := mul_le_mul_of_nonneg_left
      (hi'.trans (abs_sub_le _ (gridTotal S f n ω (min i K)) _)) hR.le
    rw [bandWidth,sqrt_div hw.le,mul_left_comm (sqrt (population n)),
      mul_div_cancel₀ _ hR.ne',mul_add] at htot
    unfold x at htail ⊢
    linarith only [htot,htail,hg]
  · exact Or.inl hω

theorem Kernel.band_bound (h : Kernel M C)
    (ht : TotalControl (.gaussian M) n (A / sqrt (population n)))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (he : 0 < ε)
    (hE : (runLaw M.toSamplerData n).real Eᶜ ≤ η)
    (hc : ∀ F ⊆ E, Control (.gaussian M) n a F (B * sqrt (r s) / sqrt (population n)))
    (hcut : (runLaw M.toSamplerData n).real {ω | ∃ i, r s ≤
      |gridTotal (.gaussian M) (rankMark M a) n ω i - a|} ≤ η)
    (ha : a ∈ Ioc (0:ℝ) (2*r s))
    (hj : 2 * remainingWeight n j ≤ r 1)
    (hnoise : L2Cap (runLaw M.toSamplerData n)
      (lateNoiseSup (.gaussian M) (rankMark M a) n j)
      (D * sqrt ((a + 1 / population n) * remainingWeight n j)))
    (hsmall : bandConstant C A B D * sqrt (remainingWeight n j) ≤ η * ε / 2)
    (hu : 3 * sqrt (remainingWeight n j * r s) ≤ remainingWeight n j)
    (hn : 1 / population n ≤ remainingWeight n j * r s)
    (hη : A / sqrt (population n) / sqrt (remainingWeight n j * r s) ≤ η) :
    (runLaw M.toSamplerData n).real {ω | ∃ i ≥ j, ε * bandWidth n s ≤
      |gridTotal (.gaussian M) (rankMark M a) n ω i -
        gridTotal (.gaussian M) (rankMark M a) n ω j|} ≤ 5*η := by
  let v := remainingWeight n j
  let u := sqrt (v * r s)
  let b := 3*u/v
  have hv : 0 < v := exp_pos _
  have hw : 0 < r s := exp_pos _
  have hu0 : 0 < u := by unfold u; positivity
  have hu' : 3*u ≤ v := hu
  have hs : u^2 = v * r s := sq_sqrt (by positivity)
  have huv : u < remainingWeight n j := show u < v by linarith
  have hb : b ≤ 1 := (div_le_one hv).mpr hu'
  have hb' : v*b = 3*u := mul_div_cancel₀ _ hv.ne'
  have hbu : b*u = 3*r s := by
    apply mul_left_cancel₀ hv.ne'
    rw [← mul_assoc,hb']
    linarith only [hs]
  obtain ⟨k,hjk,hk,hk'⟩ := weight_cross hu0 huv
  obtain ⟨F,hF,hp,hstart,hm,hstop⟩ := band_region ht hE hcut ha.2 hw hb hbu hu0 huv
    (hj.trans (Real.exp_le_one_iff.mpr (by norm_num))) hk hk' hη
  have hvar := h.band_variation ht (hc F hF) hA hB hD hu0 huv hw hs hb' hb
    (by unfold b; positivity) ha.1.le ha.2 (hn.trans_eq hs.symm) hj hjk hk hk'
    hstart hm hstop (rankMark_measurable M a) (rankMark_bound M a)
    (fun _ hx => ite_eq_right hx.not_gt) hnoise
  apply band_truncate (rankMark_bound M a) hp he hvar
  unfold u v
  rw [sqrt_mul hv.le,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hsmall (sqrt_nonneg _)).trans_eq (by ring)

end ParticleReview.Shrinking.Small
