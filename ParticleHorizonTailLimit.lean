module

public import ParticleHorizonTail

/-! # Late totals on the root-population scale

A mark with vanishing oscillation near zero mass includes the likelihood.
A fixed clearance estimates the error relative to the remaining weight
simultaneously at all later events. Thus bounded root-population times
remaining weight suffices for equivalence to the infinite sum.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {f : Point d → ℝ}
  {ε B D : ℝ}

/-- No control on an individual shell outside the shrinking region is needed. -/
def VanishingOscillation (M : Model d) (f : Point d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b l u : ℝ, 0 ≤ b ∧ u - l < ε ∧
    ∀ x, M.mass x < r b → f x ∈ Icc l u

theorem likelihood_oscillation (M : Model d) : VanishingOscillation M M.likelihood := by
  intro ε hε
  obtain ⟨b,hb,h⟩ := exists_likelihood_cut M (half_pos hε)
  exact ⟨b,1-ε/2,1,hb,by linarith,fun x hx => ⟨(h x hx).le,M.likelihood_le_one x⟩⟩

theorem infiniteTotal_tail_cut (bf : ∀ x, |f x| ≤ B) (hf : VanishingOscillation M f)
    (hε : 0 < ε) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ (n : ℕ) (ω : Noise M.toSamplerData n) (j k : ℕ),
      S.currentMass n ω j < r b → j ≤ k →
      |infiniteTotal S f n ω - gridTotal S f n ω k| < remainingWeight n k * ε := by
  obtain ⟨b,l,u,hb,hu,h⟩ := hf ε hε
  refine ⟨b,hb,fun n ω j k hj hk => ?_⟩
  have hr : ∀ x, M.mass x ≤ S.currentMass n ω k → f x ∈ Icc l u :=
    fun x hx => h x (hx.trans_lt ((S.antitone_currentMass n ω hk).trans_lt hj))
  exact (infiniteTotal_tail_oscillation S bf hr).trans_lt
    (mul_lt_mul_of_pos_left hu (Real.exp_pos _))

/-- Choose a fixed horizon for the desired relative accuracy. One event
then controls every later index, even one chosen from the whole stream. -/
theorem infiniteTotal_tail_bound (hrev : S.Reversible) (bf : ∀ x, |f x| ≤ B)
    (hf : VanishingOscillation M f) (hε : 0 < ε) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ p : ℕ, 0 < p → ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (runLaw M.toSamplerData n).real {ω | ∃ k, completed n H ≤ k ∧
        remainingWeight n k * ε ≤ |infiniteTotal S f n ω - gridTotal S f n ω k|} ≤
        C / Real.sqrt (population n)^p := by
  obtain ⟨b,hb,h⟩ := infiniteTotal_tail_cut S bf hf hε
  refine ⟨b+1,by positivity,fun p hp => ?_⟩
  obtain ⟨C,hC,hc⟩ := hit_failure_bound S hrev hb (lt_add_one b) p hp
  refine ⟨C,hC,fun n => le_trans (measureReal_mono ?_) (hc n)⟩
  rintro ω ⟨k,hk,hbig⟩
  exact le_of_not_gt fun hj => hbig.not_gt (h n ω _ k hj hk)

/-- Uniform over shrinking tolerances, including the boundary scale
`D / √N`. A choice of tolerance may use the entire row. -/
theorem infiniteTotal_stopped_root_bound (hrev : S.Reversible) (bf : ∀ x, |f x| ≤ B)
    (hf : VanishingOscillation M f) (hD : 0 < D) (hε : 0 < ε) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | ∃ δ : ℝ, 0 < δ ∧ Real.sqrt (population n) * δ ≤ D ∧
        ε ≤ |Real.sqrt (population n) *
          (infiniteTotal S f n ω - gridTotal S f n ω (S.stopIndex n ω δ))|} ≤
        C / Real.sqrt (population n)^p := by
  obtain ⟨H,hH,hh⟩ := infiniteTotal_tail_bound S hrev bf hf (div_pos hε hD)
  obtain ⟨C,hC,hc⟩ := hh p hp
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine ⟨C,hC,?_⟩
  filter_upwards [((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop D).eventually_lt_const
      (show 0 < r H from Real.exp_pos _)] with n hn
  refine le_trans (measureReal_mono ?_) (hc n)
  rintro ω ⟨δ,hδ,hs,hbad⟩
  have hsqrt : 0 < Real.sqrt (population n) := by unfold population; positivity
  have hd : δ < r H := ((le_div_iff₀' hsqrt).mpr hs).trans_lt hn
  let k := index S hδ n ω
  refine ⟨k,(completed_lt_index S hδ hH hd n ω).le,?_⟩
  rw [abs_mul,abs_of_pos hsqrt,← PositivePayoff.likelihood_index S hδ] at hbad
  apply (mul_le_mul_iff_right₀ hsqrt).mp
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (weight_le S hδ n ω) hsqrt.le).trans hs)
    (div_pos hε hD).le).trans ((mul_div_cancel₀ ε hD.ne').le.trans hbad)

end ParticleReview.Shrinking
