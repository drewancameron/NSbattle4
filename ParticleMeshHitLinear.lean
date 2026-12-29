module

public import ParticleMeshHitPeak
import all ParticleMeshHitTransfer
import ParticleLateCriticalRegion
import Mathlib.Analysis.Calculus.DSlope

/-! # Linearizing the strict hit at the population mesh

All three logarithms are linearized on the same row. The empirical
likelihood deficit can be read at the deterministic index. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {ρ p : ℝ}

private theorem mesh_log_uniform {z B ε : ℝ} (hz : 0 < z) (hb : 0 < B) (he : 0 < ε)
    (hp : 0 < p) :
    ∀ᶠ n in atTop, ∀ x : ℝ, (population n)^p * |x-z| ≤ B →
      |(population n)^p * (log x - log z - (x-z) / z)| < ε := by
  have hg : ContinuousAt (dslope log z) z :=
    continuousAt_dslope_same.mpr (Real.differentiableAt_log hz.ne')
  obtain ⟨a,ha,hd⟩ := Metric.continuousAt_iff.mp hg _ (div_pos he hb)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [(((tendsto_rpow_atTop hp).comp hN).const_div_atTop B).eventually_lt_const ha]
    with n hn
  intro x hx
  have hR : 0 < (population n)^p := by unfold population; positivity
  have h := hd (show dist x z < a by
    rw [Real.dist_eq]; exact ((le_div_iff₀' hR).mpr hx).trans_lt hn)
  rw [Real.dist_eq,dslope_same,Real.deriv_log] at h
  rw [← sub_smul_dslope log z x,smul_eq_mul,div_eq_mul_inv,← mul_sub,← mul_assoc,
    abs_mul,abs_mul,abs_of_pos hR]
  exact (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans_lt ((lt_div_iff₀' hb).mp h)

theorem mesh_remainder_tight (hδ : ∀ n, 0 < δ n) (hp : p ≤ 1/2)
    {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, (runLaw M.toSamplerData n).real {ω |
      B ≤ (population n)^p * |normalizedRemainder M δ n ω - M.evidence|} ≤ η := by
  obtain ⟨C,hC,hcap⟩ := gaussian_allTotal_index M (EvidenceBounds.likelihood M).meas
    (fun x => (abs_of_pos (M.likelihood_pos x)).trans_le (M.likelihood_le_one x))
  let L := C / η + 1
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L+1,by positivity,fun n => ?_⟩
  let K := fun ω => stopIndex M.toSamplerData n ω (δ n)
  have hl := Small.cap_exception (hcap n K) hL
  have hh : C / L ≤ η := (div_le_iff₀' hL).mpr
    ((div_le_iff₀ hη).mp (lt_add_one _).le)
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn := zero_lt_one.trans_le hN
  have hR := rpow_pos_of_pos hn p
  have hr : (population n)^p ≤ sqrt (population n) := by
    rw [sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN hp
  have hs : (population n)^p / population n ≤ 1 :=
    (div_le_one hn).mpr (hr.trans (sqrt_le_self_iff.mpr (Or.inr hN)))
  refine (measureReal_mono ?_).trans (hl.trans hh)
  intro ω hω
  let T := total M.toSamplerData n ω (K ω)
  have hx := mul_le_mul_of_nonneg_left (normalizedRemainder_gap M hδ n ω) hR.le
  rw [mul_one_div] at hx
  have hy := mul_le_mul_of_nonneg_left
    (abs_sub_le (normalizedRemainder M δ n ω) T M.evidence) hR.le
  change L ≤ |sqrt (population n) *
    (gridTotal (.gaussian M) M.likelihood n ω (K ω) - M.evidence)|
  have hg : gridTotal (.gaussian M) M.likelihood n ω (K ω) = T :=
    RefreshSchedule.gaussian_total M n ω (K ω)
  rw [hg,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (abs_nonneg _))
  change (population n)^p * |normalizedRemainder M δ n ω - T| ≤ _ at hx
  change L + 1 ≤ _ at hω
  change L ≤ (population n)^p * |T - M.evidence|
  linarith only [hω,hx,hy,hs]

private theorem likelihood_mesh_gap {A B : ℝ} (n j k : ℕ) (ω : Noise M.toSamplerData n)
    (hb : 0 < B)
    (h : ∀ x, M.mass x < A → 1-B ≤ M.likelihood x)
    (hj : (RefreshSchedule.gaussian M).currentMass n ω j < A)
    (hk : (RefreshSchedule.gaussian M).currentMass n ω k < A) :
    |liveMean M.toSamplerData n ω j M.likelihood - 1| ≤ B ∧
    |liveMean M.toSamplerData n ω j M.likelihood - liveMean M.toSamplerData n ω k M.likelihood| ≤
      B * |(j : ℝ) / population n - k / population n| := by
  let f := fun x => min (1-M.likelihood x) B
  have hf (x) : f x ∈ Set.Icc 0 B :=
    ⟨le_min (sub_nonneg.mpr (M.likelihood_le_one x)) hb.le,min_le_right ..⟩
  have he (i : ℕ) (hi : (RefreshSchedule.gaussian M).currentMass n ω i < A) :
      liveMean M.toSamplerData n ω i f = 1 - liveMean M.toSamplerData n ω i M.likelihood := by
    have hh (a : Label n) : f (live M.toSamplerData n ω i a) =
        1 - M.likelihood (live M.toSamplerData n ω i a) := by
      have ha := ((RefreshSchedule.gaussian M).mass_live_le_currentMass n ω i a).trans_lt hi
      rw [RefreshSchedule.gaussian_live] at ha
      exact min_eq_left (sub_le_comm.mp (h _ ha))
    simp only [liveMean,hh,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Label,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat,mul_one]
    field_simp
  have hh := abs_liveMean (.gaussian M)
    (fun x => (abs_of_nonneg (hf x).1).trans_le (hf x).2) n ω j
  rw [RefreshSchedule.gaussian_liveMean,he j hj,abs_sub_comm] at hh
  have hg := liveMean_gap M n ω hf j k
  rw [he j hj,he k hk,sub_sub_sub_cancel_left,abs_sub_comm] at hg
  exact ⟨hh,hg⟩

end ParticleReview.Shrinking
