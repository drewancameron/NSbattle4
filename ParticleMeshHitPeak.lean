module

public import ParticleMeshHitLaw
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # A rank asymptotic gives both population-mesh likelihood deficits

The hypothesis concerns the one-dimensional likelihood as a function
of prior mass. The deterministic crossing keeps its exact centre. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {ρ p c : ℝ}

def MeshPeak (p c : ℝ) : Prop :=
  Tendsto (fun z : ℝ => (1 - M.likelihoodMass z) / z^p) (𝓝[>] 0) (𝓝 c)

theorem mesh_peak_uniform (hp : 0 < p) (hc : MeshPeak M p c) {A ε : ℝ}
    (ha : 0 < A) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ Set.Icc (0:ℝ) (A / population n),
      |(population n)^p * (1 - M.likelihoodMass z) - c * (population n * z)^p| ≤ ε := by
  have h := Metric.tendsto_nhds.mp hc _ (div_pos he (rpow_pos_of_pos ha p))
  obtain ⟨u,hu,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [(hN.const_div_atTop A).eventually_lt_const hu] with n hn
  intro z hz
  rcases hz.1.eq_or_lt with hzero|hz'
  · subst z
    simpa [likelihoodMass_zero,Real.zero_rpow hp.ne'] using he.le
  have hh : dist ((1 - M.likelihoodMass z) / z^p) c < ε / A^p :=
    hsub ⟨hz',hz.2.trans_lt hn⟩
  rw [Real.dist_eq] at hh
  have hn' : 0 < population n := by unfold population; positivity
  rw [show (population n)^p * (1 - M.likelihoodMass z) - c * (population n * z)^p =
    ((1 - M.likelihoodMass z) / z^p - c) * (population n * z)^p by
      rw [Real.mul_rpow hn'.le hz'.le]; field_simp,abs_mul,
    abs_of_pos (rpow_pos_of_pos (mul_pos hn' hz') _)]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_pos hn' hz').le
    ((le_div_iff₀' hn').mp hz.2) hp.le) (abs_nonneg _)).trans
      ((lt_div_iff₀ (rpow_pos_of_pos ha p)).mp hh).le

theorem mesh_peak_live (hp : 0 < p) (hc : MeshPeak M p c) {A ε : ℝ}
    (ha : 0 < A) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (ω : Noise M.toSamplerData n) (k : ℕ),
      (RefreshSchedule.gaussian M).currentMass n ω k < A / population n →
      |(population n)^p * (1 - liveMean M.toSamplerData n ω k M.likelihood) -
        c * meshMoment M p n ω k| ≤ ε := by
  filter_upwards [mesh_peak_uniform M hp hc ha he] with n hn
  intro ω k hk
  let X := live M.toSamplerData n ω k
  have hi (i : Label n) : |(population n)^p * (1 - M.likelihood (X i)) -
      c * (population n * M.mass (X i))^p| ≤ ε := by
    have h := ((RefreshSchedule.gaussian M).mass_live_le_currentMass n ω k i).trans_lt hk
    rw [RefreshSchedule.gaussian_live] at h
    rw [← M.likelihoodMass_mass]
    exact hn _ ⟨ENNReal.toReal_nonneg,h.le⟩
  have hs := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_sub_distrib] at hs
  simp only [Finset.sum_const,Finset.card_univ,Label,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_ofNat,mul_one] at hs
  have hn' : 0 < population n := by unfold population; positivity
  rw [← mul_le_mul_iff_right₀ hn',← abs_of_pos hn',← abs_mul]
  simp only [abs_of_pos hn']
  unfold meshMoment liveMean
  unfold population at *
  unfold X at hs
  field_simp
  exact hs

theorem mesh_crossing_mass (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    Tendsto (fun n => population n * r (t n)) atTop (𝓝 (ρ * M.evidence)) := by
  have hh := centre_ratio M hδ (mesh_tolerance_zero hρ) (fun n => (ht n).1)
    (fun n => (likelihood_gap_eq M _ _).mpr (ht n).2)
  apply (hρ.mul hh).congr
  intro n
  field_simp [(hδ n).ne']

private theorem mesh_peak_integral (hp : 0 < p) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ z in (0:ℝ)..r s, (population n)^p * (1 - M.likelihoodMass z) -
      c * (population n * z)^p) =
    r s * ((population n)^p * (1 - fluidLiveMean M s M.likelihood) -
      c * (population n * r s)^p / (p+1)) := by
  have hN : 0 < population n := by unfold population; positivity
  have hr : 0 < r s := exp_pos _
  have hL := M.continuous_likelihoodMass
  have hP : Continuous (fun z : ℝ => (population n * z)^p) :=
    (continuous_const.mul continuous_id').rpow_const fun _ => Or.inr hp.le
  have he : (∫ z in (0:ℝ)..r s, (population n * z)^p) =
      (population n)^p * (∫ z in (0:ℝ)..r s, z^p) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hr.le]
    intro z hz
    exact Real.mul_rpow hN.le hz.1
  have hi : Continuous (fun z => (population n)^p * (1 - M.likelihoodMass z)) :=
    continuous_const.mul (continuous_const.sub hL)
  have hj : Continuous (fun z : ℝ => c * (population n * z)^p) := continuous_const.mul hP
  rw [intervalIntegral.integral_sub (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,he,
    intervalIntegral.integral_sub intervalIntegrable_const (hL.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,← remainderCentre_eq_integral_mass M hs,
    integral_rpow (Or.inl (by linarith : -1 < p)),Real.zero_rpow (by positivity : p+1 ≠ 0),
    Real.rpow_add_one hr.ne', Real.mul_rpow hN.le hr.le]
  change _ = r s * ((population n)^p * (1 - remainderCentre M s / r s) - _)
  field_simp
  ring

theorem mesh_peak_fluid (hp : 0 < p) (hc : MeshPeak M p c)
    (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    Tendsto (fun n => (population n)^p * (1 - fluidLiveMean M (t n) M.likelihood))
      atTop (𝓝 (c * (ρ * M.evidence)^p / (p+1))) := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hu := mesh_crossing_mass M hδ hρ ht
  have h := ((hu.rpow_const (Or.inr hp.le)).const_mul c).div_const (p+1)
  let A := ρ * M.evidence + 1
  have hA : 0 < A := by unfold A; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [mesh_peak_uniform M hp hc hA (half_pos he),
    hu.eventually_le_const (lt_add_one _),Metric.tendsto_nhds.mp h _ (half_pos he)] with n hn hb hh
  have hN : 0 < population n := by unfold population; positivity
  have hR : 0 < r (t n) := exp_pos _
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r (t n))
    (C := ε/2) (f := fun z => (population n)^p * (1 - M.likelihoodMass z) -
      c * (population n * z)^p) (by
        rw [Set.uIoc_of_le hR.le]
        intro z hz'
        rw [Real.norm_eq_abs]
        exact hn z ⟨hz'.1.le,hz'.2.trans ((le_div_iff₀' hN).mpr hb)⟩)
  rw [mesh_peak_integral M hp n (ht n).1.le,Real.norm_eq_abs,abs_mul,sub_zero,
    abs_of_pos hR,mul_comm (ε/2),mul_le_mul_iff_right₀ hR,← Real.dist_eq] at hi
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hi hh).trans_eq (add_halves ε))

end ParticleReview.Shrinking
