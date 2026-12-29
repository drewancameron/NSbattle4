module

public import ParticleOccupancyStopTimeDeficit
public import ParticleLateStopMedian
import all ParticleLateStopMedian

/-! # A median obstruction below one population mesh width

For each fixed lower bound on the root-population deficit scale, a
single positive shift loses a fixed amount of probability on every
sufficiently large row satisfying that bound. No independence of the
live cloud and corrected time is required. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

private theorem submesh_margin_choice {p C D c v : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hC : 0 < C) (hc : 0 < c) (hv : 0 < v) :
    ∃ a : ℝ, 0 < a ∧ v * (C * a^p) ≤ 1 ∧ D * a ≤ c * (v * (C * a^p)) := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have h := hN.const_div_atTop 1
  have h₁ := ((stop_rpow_zero h hp).const_mul C).const_mul v
  have h₂ := (stop_rpow_zero h (sub_pos.mpr hp')).const_mul D
  simp only [mul_zero] at h₁ h₂
  obtain ⟨m,hm,hl⟩ := ((h₁.eventually_le_const one_pos).and
    (h₂.eventually_le_const (show 0 < c * (v * C) by positivity))).exists
  let a := 1 / population m
  have ha : 0 < a := by unfold a population; positivity
  refine ⟨a,ha,hm,?_⟩
  have hh := mul_le_mul_of_nonneg_right hl (Real.rpow_pos_of_pos ha p).le
  change D * a^(1-p) * a^p ≤ _ at hh
  rw [mul_assoc,← Real.rpow_add ha,sub_add_cancel,Real.rpow_one,mul_assoc,mul_assoc] at hh
  exact hh

private theorem submesh_log_loss {s R v e L m : ℝ} (hL : 0 < L) (hm : 0 < m)
    (hs : 0 < s) (hR : 0 < R) (he : 0 < e) (hr : v ≤ R/s)
    (hl : e ≤ s * (1-L)) (hf : s * (1-m) ≤ e/4) :
    R * log (L/m) ≤ -(v*e)/2 := by
  have hu := stop_mean_log hL hm hs he hl hf
  calc
    _ = R/s * (s * log (L/m)) := by field_simp
    _ ≤ R/s * (-e/2) := mul_le_mul_of_nonneg_left hu (div_pos hR hs).le
    _ ≤ v * (-e/2) := mul_le_mul_of_nonpos_right hr (by linarith)
    _ = _ := by ring

theorem submesh_time_margin (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hdim : 4 * M.b < (d:ℝ)) {v : ℝ} (hv : 0 < v) :
    ∃ u b : ℝ, 0 < u ∧ 0 < b ∧ ∀ᶠ n in atTop, v ≤ occupancyTimeRatio M δ n →
      (runLaw M.toSamplerData n).real {ω |
        sqrt (population n) * (t n - firstHitTime M (δ n) n ω) ≤ u} ≤ 1/2 - b := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : peakExponent M < 1 := (div_lt_iff₀ hd).mpr (by linarith only [hdim,hd])
  have hZ : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hV := toNNReal_pos.mpr (lateVariance_pos M)
  obtain ⟨c,hc,h⟩ := gaussian_left_loss hV (half_pos hZ)
  obtain ⟨C,D,hC,_,hdef⟩ := submesh_live_deficit M
  obtain ⟨a,ha,ha',hcost⟩ := submesh_margin_choice (D := D) (peakExponent_pos M) hp hC hc hv
  let e := C * a^(peakExponent M)
  have he : 0 < e := by unfold e; positivity
  have he' := mul_pos hv he
  have hclt := (shrinking_time_corrected_all M hδ (mesh_tolerance_zero hρ) ht).1
  have hlim := stop_cdf hclt (-(M.evidence/2*(v*e)/2)) (neg_ne_zero.mpr (by positivity))
  have hlt : (gaussianReal 0 (lateVariance M).toNNReal).real (Iic (-(M.evidence/2*(v*e)/2))) <
      1/2 - 2*c*(v*e) := (h he' ha').trans_lt (by linarith only [mul_pos hc he'])
  refine ⟨v*e/4,c*(v*e),by positivity,by positivity,?_⟩
  filter_upwards [hdef hδ (mesh_tolerance_zero hρ) a ha,
    (submesh_fluid_deficit M hδ hρ ht).eventually_le_const (show 0 < e/4 by positivity),
    hlim.eventually_lt_const hlt] with n hprob hf hcorr
  intro hr
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (hprob.trans hcost) hcorr.le).trans (by unfold e; linarith)))
  intro ω hω
  apply or_iff_not_imp_left.mpr
  intro hmiss
  have hm : 0 < fluidLiveMean M (t n) M.likelihood :=
    div_pos (remainderCentre_pos M (ht n).1.le) (Real.exp_pos _)
  have hlog := submesh_log_loss (stopMean_pos M δ n ω) hm
    (Real.rpow_pos_of_pos (occupancyNorm_pos n (δ n)) (peakExponent M))
    (show 0 < sqrt (population n) by unfold population; positivity) he hr
    (le_of_not_gt hmiss) hf
  change sqrt (population n) * (t n - firstHitTime M (δ n) n ω) ≤ v*e/4 at hω
  change sqrt (population n) * M.evidence * (t n - firstHitTime M (δ n) n ω +
    log (stopMean M δ n ω / fluidLiveMean M (t n) M.likelihood)) ≤ -(M.evidence/2*(v*e)/2)
  linarith only [mul_le_mul_of_nonneg_left hω hZ.le,
    mul_le_mul_of_nonneg_left hlog hZ.le]

end ParticleReview.Shrinking
