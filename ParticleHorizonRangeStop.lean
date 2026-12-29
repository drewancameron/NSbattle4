module

public import ParticleHorizonRange

/-! # Control of live errors through a shrinking-tolerance stop

For each deterministic tolerance floor a single outer probability
bounds failures anywhere in the run up to any stop with tolerance
between that floor and a fixed small cutoff. Time zero and the live
cloud just after the stopping replacement are included. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {B ε : ℝ}

/-- Choose the floor δ before observing the row. The tested tolerance
ρ can then range over the whole indicated interval. -/
theorem stopped_live_uniform_bound (hrev : S.Reversible) (B : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : ℕ, 0 < p → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ δ : ℝ, 0 < δ → δ < η → ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ B) →
      (runLaw M.toSamplerData n).real {ω | ∃ ρ : ℝ, δ ≤ ρ ∧ ρ < η ∧
        ∃ t ∈ Icc 0 ((S.stopIndex n ω ρ : ℝ) / population n),
          ε ≤ |S.liveMean n ω (completed n t) f - fluidLiveMean M t f|} ≤
      C * (exp (recordExponent M * (-log δ)) / sqrt (population n))^p := by
  obtain ⟨η,hη,hη₁,h⟩ := horizon_stop_bound S hrev
  refine ⟨η,hη,fun p hp => ?_⟩
  obtain ⟨C,hC,hc⟩ := h p hp
  obtain ⟨A,hA,ha⟩ := live_horizon_bound S hrev B hε p hp
  let b := 1 + |log M.evidence|
  let a := recordExponent M
  have hab : 0 < a := recordExponent_pos M
  refine ⟨C + A * exp (a*b)^p,by positivity,?_⟩
  filter_upwards [hc] with n hn
  intro δ hδ hs f hf bf
  have hl := log_nonpos hδ.le (hs.le.trans hη₁)
  have hH : 0 ≤ b - log δ := sub_nonneg.mpr (hl.trans (by unfold b; positivity))
  have he : 1 ≤ exp (a * (-log δ)) := one_le_exp_iff.mpr (mul_nonneg hab.le (neg_nonneg.mpr hl))
  have hst : C / sqrt (population n)^p ≤ C * (exp (a * (-log δ)) / sqrt (population n))^p := by
    rw [div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hC (one_le_pow₀ he)) (by positivity)
  have hshift : exp (a * (b - log δ)) / sqrt (population n) =
      exp (a*b) * (exp (a*(-log δ)) / sqrt (population n)) := by
    rw [sub_eq_add_neg,mul_add,exp_add,mul_div_assoc]
  have hlive := ha hH n hf bf
  rw [hshift,mul_pow,← mul_assoc] at hlive
  rw [add_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add ((hn δ hδ).trans hst) hlive))
  rintro ω ⟨ρ,hρ,hr,t,ht,he'⟩
  rcases lt_or_ge (b - log δ) ((S.stopIndex n ω ρ : ℝ) / population n) with hk | hk
  · exact Or.inl ⟨ρ,hρ,hr,hk⟩
  · exact Or.inr ⟨t,⟨ht.1,ht.2.trans hk⟩,he'⟩

variable {f : ℕ → Point d → ℝ} {δ : ℕ → ℝ}

/-- Uniform in time through the uncapped likelihood stop on each actual
row, for one deterministic but possibly population-dependent mark. -/
theorem stopped_live_lln (hrev : S.Reversible) (hf : ∀ n, Measurable (f n))
    (bf : ∀ n x, |f n x| ≤ B) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hr : Tendsto (fun n => exp (recordExponent M * (-log (δ n))) /
      sqrt (population n)) atTop (𝓝 0)) (hε : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ∃ t ∈ Icc 0 ((S.stopIndex n ω (δ n) : ℝ) / population n),
        ε ≤ |S.liveMean n ω (completed n t) (f n) - fluidLiveMean M t (f n)|})
      atTop (𝓝 0) := by
  obtain ⟨η,hη,h⟩ := stopped_live_uniform_bound S hrev B hε
  obtain ⟨C,_,hc⟩ := h 1 one_pos
  have hl := hr.const_mul C
  rw [mul_zero] at hl
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ hl
  filter_upwards [hc,hd.eventually_lt_const hη] with n hn hs
  have hk := hn (δ n) (hδ n) hs (hf n) (bf n)
  rw [pow_one] at hk
  refine le_trans (measureReal_mono ?_) hk
  exact fun _ hω => ⟨δ n,le_rfl,hs,hω⟩

/-- A sufficient rate is a negative log tolerance eventually at most
c log N with c strictly below the exponent threshold. -/
theorem stopped_live_log_lln (hrev : S.Reversible) (hf : ∀ n, Measurable (f n))
    (bf : ∀ n x, |f n x| ≤ B) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    {c : ℝ} (hc : c < 1 / (2 * recordExponent M))
    (hl : ∀ᶠ n in atTop, -log (δ n) ≤ c * log (population n)) (hε : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ∃ t ∈ Icc 0 ((S.stopIndex n ω (δ n) : ℝ) / population n),
        ε ≤ |S.liveMean n ω (completed n t) (f n) - fluidLiveMean M t (f n)|})
      atTop (𝓝 0) :=
  stopped_live_lln S hrev hf bf hδ hd (exp_horizon_log (recordExponent_pos M) hc hl) hε

end ParticleReview.Shrinking
