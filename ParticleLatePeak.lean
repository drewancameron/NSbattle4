module

public import ParticleLatePeakGeometry
public import ParticleShrinkingCentre
public import ParticlePayoffScalar
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Separation of attainable and fluid likelihood scales

When the dimension exceeds four times the likelihood exponent, a small
mass cut can be both too rare for order N log N proposals and large
enough to have an exterior likelihood deficit above the root-N scale.
The fluid crossing for a smaller polynomial tolerance has a negligible
deficit on that scale.
-/

@[expose] public section
noncomputable section
open Filter Real NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {c C : ℝ}

private theorem logN_atTop : Tendsto (fun n => log (population n)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop (2:ℝ)
    tendsto_natCast_atTop_atTop)

theorem peak_mass_small (hc : 1 < c) :
    Tendsto (fun n => population n * log (population n) * r (c * log (population n)))
      atTop (𝓝 0) := by
  apply ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (c-1)
    (sub_pos.mpr hc)).comp logN_atTop).congr
  intro n
  have hN : 0 < population n := by unfold population; positivity
  simp only [Function.comp_apply,r,Real.rpow_one]
  rw [show -(c-1) * log (population n) = log (population n) - c * log (population n) by ring,
    sub_eq_add_neg,exp_add,exp_log hN]
  ring

private theorem sqrt_exp (n : ℕ) :
    sqrt (population n) = exp (log (population n) / 2) := by
  rw [exp_half,exp_log (by unfold population; positivity)]

theorem peak_fluid_crossing (hC : 0 < C) (hg : 1/2 < peakExponent M * C)
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) =
      r (C * log (population n)) * deadCentre M (t n)) :
    Tendsto (fun n => sqrt (population n) * (1 - fluidLiveMean M (t n) M.likelihood))
      atTop (𝓝 0) := by
  let δ n := r (C * log (population n))
  have hp (n) : 0 < δ n := exp_pos _
  have hd : Tendsto δ atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (logN_atTop.const_mul_atTop hC)
  have hc (n) := (likelihood_gap_eq M _ _).mpr (ht n).2
  have h := centre_log M hp hd (fun n => (ht n).1) hc
  simp only [δ,r,log_exp] at h
  have he := centre_atTop M hp hd (fun n => (ht n).1) hc
  obtain ⟨A,_,hA⟩ := fluid_deficit_bound M
  have hu : Tendsto (fun n => sqrt (population n) * (A * exp (-(peakExponent M * t n))))
      atTop (𝓝 0) := by
    have h₁ := tendsto_exp_neg_atTop_nhds_zero.comp
      (logN_atTop.const_mul_atTop (sub_pos.mpr hg))
    have h₂ := (Real.continuous_exp.continuousAt.tendsto.comp (h.const_mul (peakExponent M)).neg).const_mul A
    have hp' := h₁.mul h₂
    rw [zero_mul] at hp'
    apply hp'.congr
    intro n
    simp only [Function.comp_apply]
    rw [sqrt_exp,mul_left_comm _ A,mul_left_comm (exp (_ / 2)) A,← exp_add,← exp_add]
    ring_nf
  apply squeeze_zero' _ _ hu
  · filter_upwards [he.eventually hA] with n hn
    exact mul_nonneg (sqrt_nonneg _) hn.1
  · filter_upwards [he.eventually hA] with n hn
    exact mul_le_mul_of_nonneg_left hn.2 (sqrt_nonneg _)

/-- A polynomial tolerance and a larger inaccessible mass cut with
opposite root-N deficit limits. -/
theorem highDim_peak (hd : 4 * M.b < (d:ℝ)) :
    ∃ (c C : ℝ) (η : ℕ → ℝ), 1 < c ∧ c < C ∧
      Tendsto (fun n => population n * log (population n) * r (c * log (population n)))
        atTop (𝓝 0) ∧
      Tendsto (fun n => sqrt (population n) * η n) atTop atTop ∧
      (∀ᶠ n in atTop, ∀ x, r (c * log (population n)) ≤ M.mass x →
        M.likelihood x ≤ 1 - η n) ∧
      ∀ t : ℕ → ℝ, (∀ n, 0 < t n ∧ remainderCentre M (t n) =
        r (C * log (population n)) * deadCentre M (t n)) →
        Tendsto (fun n => sqrt (population n) * (1 - fluidLiveMean M (t n) M.likelihood))
          atTop (𝓝 0) := by
  have ha := peakExponent_pos M
  have hh : 1 < (1/2) / peakExponent M := by
    have hd' : 0 < (d:ℝ) := lt_trans (mul_pos (by norm_num) M.b_pos) hd
    rw [lt_div_iff₀ ha,one_mul,peakExponent,div_lt_iff₀ hd']
    linarith
  obtain ⟨c,hc,hc'⟩ := exists_between hh
  obtain ⟨C,hC⟩ := exists_gt ((1/2) / peakExponent M)
  have hgap : 0 < 1/2 - peakExponent M * c := by
    rw [sub_pos,mul_comm]
    exact (lt_div_iff₀ ha).mp hc'
  obtain ⟨a,A,hp,_,h⟩ := peak_deficit_bounds M
  let η n := a * exp (-(peakExponent M * (c * log (population n))))
  have hc0 := one_pos.trans hc
  refine ⟨c,C,η,hc,hc'.trans hC,peak_mass_small hc,?_,?_,
    peak_fluid_crossing M (hc0.trans (hc'.trans hC)) ?_⟩
  · apply ((tendsto_exp_atTop.comp (logN_atTop.const_mul_atTop hgap)).const_mul_atTop hp).congr
    intro n
    simp only [Function.comp_apply,η]
    rw [sqrt_exp,mul_left_comm (exp (_ / 2)) a,← exp_add]
    ring_nf
  · exact ((logN_atTop.const_mul_atTop hc0).eventually h).mono fun _ hn => hn.1
  · rw [mul_comm]
    exact (div_lt_iff₀ ha).mp hC

end ParticleReview.Shrinking
