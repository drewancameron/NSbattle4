module

public import ParticleBandTailBound
import ParticleBandGeometry
import ParticleLateSmallKernel
import ParticleLateSmallNoise

/-! # Late increments of strict rank totals inside the band

Fix an integer horizon J before taking the population limit. For any
deterministic cut at most twice the crossing rank, the entire subsequent
change is negligible on the band scale as J tends to infinity. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
open ParticleReview.Shrinking.Small
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

/-- The exceptional probability bound is uniform over the deterministic
level. The event contains every later completed index on the same row. -/
theorem band_late_increment (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {ε η : ℝ} (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ n in atTop, ∀ a ∈ Ioc (0:ℝ) (2 * r (t n)),
      (runLaw M.toSamplerData n).real {ω | ∃ k ≥ completed n J, ε * bandWidth n (t n) ≤
        |gridTotal (.gaussian M) (rankMark M a) n ω k -
          gridTotal (.gaussian M) (rankMark M a) n ω (completed n J)|} ≤ η := by
  let p := η / 5
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨C,hC,hc⟩ := gaussian_small_kernel M
  have h : Small.Kernel M C := ⟨hC,hc⟩
  obtain ⟨D,hD,hn⟩ := gaussian_small_noise_discounted M
  obtain ⟨A,hA,ha⟩ := gaussian_total_control M
  obtain ⟨B,hB,hctrl⟩ := band_control M hδ hd hbig ht hp
  obtain ⟨L,hL,htot⟩ := band_total M hδ hd hbig ht hp
  have hr := band_rank_zero M hδ hd ht
  have hg := band_rank_large M hδ hd hbig ht
  have hj : Tendsto (fun J : ℕ => r J) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hsmall := hj.sqrt.const_mul (bandConstant C A B D)
  rw [sqrt_zero,mul_zero] at hsmall
  filter_upwards [hj.eventually_le_const (half_pos (show 0 < r 1 from exp_pos _)),
    hsmall.eventually_le_const (show 0 < p * ε / 2 by positivity)] with J hJ hcost
  have hv : 0 < r J := exp_pos _
  have hu := (hr.const_mul (r J)).sqrt.const_mul 3
  rw [mul_zero,sqrt_zero,mul_zero] at hu
  have hu' : Tendsto (fun n => population n * (r J * r (t n))) atTop atTop := by
    apply (hg.atTop_mul_const hv).congr
    exact fun n => by ring
  have hratio := (tendsto_sqrt_atTop.comp hu').const_div_atTop A
  filter_upwards [hctrl,htot,band_levels hg L hL,hr.eventually_le_const (half_pos one_pos),
    hu.eventually_le_const hv,hu'.eventually_ge_atTop 1,hratio.eventually_le_const hp]
    with n hctrl' htot' hlevel hw hsize hmesh hratio'
  obtain ⟨E,hE,hF⟩ := hctrl'
  intro a hcut
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨hcut.1.le,hcut.2.trans (by linarith only [hw])⟩
  have hv' : remainingWeight n (completed n J) = r J := remainingWeight_integer n J
  have hN : 0 < population n := by unfold population; positivity
  have hnoise := (hn n (completed n J) ha').2 (rankMark_measurable M a)
    (rankMark_bound M a) (fun _ hx => ite_eq_right hx.not_gt)
  refine le_trans (h.band_bound (ha n) hA hB.le hD he hE (fun F hf => hF F hf a hcut.2)
    ?_ hcut ?_ hnoise ?_ ?_ ?_ ?_) (by unfold p; linarith)
  · refine (measureReal_mono ?_).trans (htot' a hcut)
    rintro ω ⟨i,hi⟩
    exact ⟨i,(sub_pos.mp hlevel.1.1).le.trans hi⟩
  · rw [hv']
    linarith only [hJ]
  · rwa [hv']
  · rwa [hv']
  · rw [hv']
    exact (div_le_iff₀' hN).mpr hmesh
  · rw [hv',div_div,← sqrt_mul hN.le]
    exact hratio'

end ParticleReview.Shrinking
