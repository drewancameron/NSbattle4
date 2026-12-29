module

public import ParticleHorizonCut

/-! # Relative mass and log clock through the first strict stop

The clock localization and the deterministic horizon bound use the same row.
A single event covers all tolerances above the prescribed positive floor,
including each stopping replacement. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {ε : ℝ}

/-- The constant is uniform in the tolerance floor. The horizon inside
the probability is the actual row-dependent stopping time. -/
theorem stopped_cutoff_uniform_bound (hrev : S.Reversible) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : ℕ, 0 < p → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ δ : ℝ, 0 < δ → δ < η →
      (runLaw M.toSamplerData n).real {ω | ∃ ρ : ℝ, δ ≤ ρ ∧ ρ < η ∧
        ∃ t ∈ Icc 0 ((S.stopIndex n ω ρ : ℝ) / population n),
          let q := S.currentMass n ω (completed n t)
          ε ≤ |q / r t - 1| ∨ ε ≤ |-log q - t|} ≤
      C * (exp (recordExponent M * (-log δ)) / sqrt (population n))^p := by
  obtain ⟨η,hη,hη₁,h⟩ := horizon_stop_bound S hrev
  refine ⟨η,hη,fun p hp => ?_⟩
  obtain ⟨C,hC,hc⟩ := h p hp
  obtain ⟨A,hA,ha⟩ := relative_cutoff_bound S hrev p hp
  let b := 1 + |log M.evidence|
  let a := recordExponent M
  have hab : 0 < a := recordExponent_pos M
  refine ⟨C + (A * exp (a*b) / min ε 1)^p,by positivity,?_⟩
  filter_upwards [hc] with n hn
  intro δ hδ hs
  have hl := log_nonpos hδ.le (hs.le.trans hη₁)
  have hH : 0 ≤ b - log δ := sub_nonneg.mpr (hl.trans (by unfold b; positivity))
  have he : 1 ≤ exp (a * (-log δ)) := one_le_exp_iff.mpr (mul_nonneg hab.le (neg_nonneg.mpr hl))
  have hst : C / sqrt (population n)^p ≤ C * (exp (a * (-log δ)) / sqrt (population n))^p := by
    rw [div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hC (one_le_pow₀ he)) (by positivity)
  have hshift : A * exp (a * (b - log δ)) / (sqrt (population n) * min ε 1) =
      A * exp (a*b) / min ε 1 * (exp (a*(-log δ)) / sqrt (population n)) := by
    rw [sub_eq_add_neg,mul_add,exp_add]
    ring
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) ((measureReal_union_le _ _).trans
    ((add_le_add ((hn δ hδ).trans hst) (ha hH n hε)).trans ?_))
  · rintro ω ⟨ρ,hρ,hr,t,ht,he'⟩
    rcases lt_or_ge (b - log δ) ((S.stopIndex n ω ρ : ℝ) / population n) with hk | hk
    · exact Or.inl ⟨ρ,hρ,hr,hk⟩
    · exact Or.inr ⟨t,⟨ht.1,ht.2.trans hk⟩,he'⟩
  · change _ + (A * exp (a*(b-log δ)) / (sqrt (population n) * min ε 1))^p ≤ _
    rw [hshift,mul_pow,add_mul]

variable {δ : ℕ → ℝ}

/-- Consistency over the entire random interval for the physical clock
and the relative maximum mass. -/
theorem stopped_cutoff_lln (hrev : S.Reversible) (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0))
    (hr : Tendsto (fun n => exp (recordExponent M * (-log (δ n))) /
      sqrt (population n)) atTop (𝓝 0)) (hε : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ∃ t ∈ Icc 0 ((S.stopIndex n ω (δ n) : ℝ) / population n),
        let q := S.currentMass n ω (completed n t)
        ε ≤ |q / r t - 1| ∨ ε ≤ |-log q - t|}) atTop (𝓝 0) := by
  obtain ⟨η,hη,h⟩ := stopped_cutoff_uniform_bound S hrev hε
  obtain ⟨C,_,hc⟩ := h 1 one_pos
  have hl := hr.const_mul C
  rw [mul_zero] at hl
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ hl
  filter_upwards [hc,hd.eventually_lt_const hη] with n hn hs
  have hk := hn (δ n) (hδ n) hs
  rw [pow_one] at hk
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hk
  exact fun _ hω => ⟨δ n,le_rfl,hs,hω⟩

/-- The same logarithmic range as for live means suffices. -/
theorem stopped_cutoff_log_lln (hrev : S.Reversible) (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0)) {c : ℝ} (hc : c < 1 / (2 * recordExponent M))
    (hl : ∀ᶠ n in atTop, -log (δ n) ≤ c * log (population n)) (hε : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ∃ t ∈ Icc 0 ((S.stopIndex n ω (δ n) : ℝ) / population n),
        let q := S.currentMass n ω (completed n t)
        ε ≤ |q / r t - 1| ∨ ε ≤ |-log q - t|}) atTop (𝓝 0) :=
  stopped_cutoff_lln S hrev hδ hd (exp_horizon_log (recordExponent_pos M) hc hl) hε

end ParticleReview.Shrinking
