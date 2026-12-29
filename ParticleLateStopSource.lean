module

public import ParticleLateStopScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Localized source costs at growing population and shrinking cuts

Both source terms divided by A^γ vanish for γ < 1/2 when the cut mass
A tends to zero above one population mesh width.
-/

@[expose] public section
noncomputable section
open Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {A : ℕ → ℝ} {γ β : ℝ}

theorem stop_rpow_zero (ha : Tendsto A atTop (𝓝 0)) (hb : 0 < β) :
    Tendsto (fun n => (A n)^β) atTop (𝓝 0) := by
  simpa only [Real.zero_rpow hb.ne'] using ha.rpow_const (Or.inr hb.le)

private theorem radius_bounds {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) :
    a ≤ wordDifferenceRadius M 1 (2*a) ∧
    wordDifferenceRadius M 1 (2*a) ≤ sqrt ((2^(M.T+1)-1)*2) * sqrt a := by
  let K := ((2:ℝ)^(M.T+1)-1)*2
  have hK : 1 ≤ K := by
    have hp : (2:ℝ) ≤ 2^(M.T+1) := le_self_pow₀ (by norm_num) (by omega)
    unfold K
    linarith
  have he : wordDifferenceRadius M 1 (2*a) = min 1 (sqrt (K * a)) := by
    rw [wordDifferenceRadius, Nat.cast_one, mul_one,← mul_assoc]
  rw [he,← Real.sqrt_mul (show 0 ≤ K from zero_le_one.trans hK)]
  exact ⟨le_min hu ((Real.le_sqrt ha.le (by positivity)).mpr
    (show a^2 ≤ K*a by rw [sq]; exact mul_le_mul_of_nonneg_right (hu.trans hK) ha.le)),
    min_le_right ..⟩

theorem stop_sourcePsi (ha : Tendsto A atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < A n)
    (hγ : γ < 1/2) :
    Tendsto (fun n => sourcePsi (wordDifferenceRadius M 1 (2*A n)) / (A n)^γ)
      atTop (𝓝 0) := by
  let K := sqrt ((2^(M.T+1)-1)*2)
  have ha' : Tendsto A atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨ha,hp⟩
  have h1 := stop_rpow_zero ha (sub_pos.mpr hγ)
  have h2 := (tendsto_log_mul_rpow_nhdsGT_zero (sub_pos.mpr hγ)).comp ha'
  have ht := (h1.sub h2).const_mul K
  rw [sub_zero,mul_zero] at ht
  apply squeeze_zero' _ _ ht
  · filter_upwards [hp] with n hn
    exact div_nonneg (sourcePsi_nonneg (wordDifferenceRadius_nonneg ..))
      (Real.rpow_nonneg hn.le _)
  filter_upwards [hp,ha.eventually_lt_const one_pos] with n hn hu
  let σ := wordDifferenceRadius M 1 (2*A n)
  obtain ⟨hl,hr⟩ := radius_bounds M hn hu.le
  have hlog : sqrt (1-log σ) ≤ 1-log (A n) := by
    have h : 1 ≤ 1-log (A n) := by linarith [Real.log_nonpos hn.le hu.le]
    refine (Real.sqrt_le_sqrt (sub_le_sub_left (Real.log_le_log hn hl) _)).trans ?_
    exact Real.sqrt_le_self_iff.mpr (Or.inr h)
  calc
    _ ≤ K * sqrt (A n) * (1-log (A n)) / (A n)^γ :=
      div_le_div_of_nonneg_right (mul_le_mul hr hlog (sqrt_nonneg _) (by unfold K; positivity))
        (by positivity)
    _ = _ := by
      simp only [Function.comp_apply,Real.rpow_sub hn,← Real.sqrt_eq_rpow]
      ring

theorem stop_sourceRho (hp : ∀ᶠ n in atTop, 1 / population n ≤ A n)
    (h0 : 0 ≤ γ) (hγ : γ < 1/2) :
    Tendsto (fun n => sourceRho n / (A n)^γ) atTop (𝓝 0) := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  let p := (1/2-γ)/2
  have hpos : 0 < p := half_pos (sub_pos.mpr hγ)
  have h1 := ((tendsto_rpow_atTop hpos).comp hN).const_div_atTop 1
  have h2 := (isLittleO_log_rpow_atTop hpos).tendsto_div_nhds_zero.comp hN
  have ht := (h1.add h2).pow 2
  rw [zero_add,zero_pow (by decide : 2 ≠ 0)] at ht
  apply squeeze_zero' _ _ ht
  · filter_upwards [hp] with n hn
    have hN' : 0 < population n := by unfold population; positivity
    exact div_nonneg (sourceRho_nonneg n)
      (Real.rpow_nonneg ((by positivity : 0 ≤ 1 / population n).trans hn) _)
  filter_upwards [hp] with n hn
  have hN' : 0 < population n := by unfold population; positivity
  apply (div_le_div_of_nonneg_left (sourceRho_nonneg n)
    (Real.rpow_pos_of_pos (by positivity : 0 < 1 / population n) γ)
    (Real.rpow_le_rpow (by positivity) hn h0)).trans_eq
  change ((1 + log (population n))^2 / sqrt (population n)) / (1 / population n)^γ =
    (1 / (population n)^p + log (population n) / (population n)^p)^2
  rw [← add_div,div_pow,← Real.rpow_mul_natCast hN'.le,
    show p * (2:ℕ) = 1/2-γ by unfold p; push_cast; ring,
    Real.rpow_sub hN',← Real.sqrt_eq_rpow,one_div,Real.inv_rpow hN'.le,div_div,
    div_eq_mul_inv (sqrt _)]

end ParticleReview.Shrinking
