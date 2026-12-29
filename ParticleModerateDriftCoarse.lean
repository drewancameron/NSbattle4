module

public import ParticleModerateDriftTail
public import ParticleModerateBracketSource

/-! # Exponential tightness for records and coarse concentration of the conditional drift -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Moderate
variable {d : ℕ}

theorem orbital (M : Model d) {h : ℕ → ℝ} (hh : Scale h) {H : ℝ} (hH : 0 ≤ H) :
    Orbital M h H := fun hp hp' => source_orbit M hh hH hp hp'

theorem tight_record (M : Model d) {h : ℕ → ℝ} (hh : Scale h) {b : ℝ} (hb : 0 ≤ b)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (bf : ∀ x, |f x| ≤ C) :
    ∀ L : ℝ, 0 < L → ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real
      {ω | A * h n ≤ |centeredRecord M n ω b f|} ≤ Real.exp (-L * h n ^ 2) := by
  obtain ⟨B,hB,hX⟩ := record_moment M hh hb (orbital M hh hb) (order_pos h) hh.order_four
  refine tight_of_moment _ hh (B := B*C)
    (mul_nonneg hB ((abs_nonneg _).trans (bf 0))) ?_
  filter_upwards [hX] with n hn
  have hu := hn f hf C bf
  have hd (ω) : ‖centeredRecord M n ω b f‖ ≤
      supError b (fun ω s => centeredRecord M n ω s f) ω :=
    le_sup_record M n ω ⟨hb,le_rfl⟩ hf bf
  exact ⟨hu.1.mono' (((measurable_recordAt M n b hf).sub_const _).const_mul _).aestronglyMeasurable
    (ae_of_all _ hd), (lpNorm_mono_real hu.1 hd).trans (hu.2.trans_eq (by ring))⟩

theorem coarse_drift (M : Model d) {h : ℕ → ℝ} (hh : Scale h) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (bf : ∀ x, |f x| ≤ C) :
    ∀ δ : ℝ, 0 < δ → Negligible (runLaw M.toSamplerData) h (fun n =>
      {ω | ∃ t ∈ Icc 0 H, δ * Real.sqrt (population n) ≤ |recordPredictiveDrift M H n ω t f|}) := by
  obtain ⟨B,hB,hX⟩ := drift_moment M hh hH (orbital M hh hH) (order_pos h) hh.order_four
  intro δ hδ L hL
  let X := fun n => supError H (fun ω s => recordPredictiveDrift M H n ω s f)
  obtain ⟨A,hA,ht⟩ := tight_of_moment (runLaw M.toSamplerData) hh (X := X) (B := B*C)
    (mul_nonneg hB ((abs_nonneg _).trans (bf 0))) (by
      filter_upwards [hX] with n hn
      exact ⟨(hn f hf C bf).1,(hn f hf C bf).2.trans_eq (by ring)⟩) L hL
  have hlim : Tendsto (fun n => A*h n / Real.sqrt (population n)) atTop (𝓝 0) := by
    simpa only [mul_div_assoc,mul_zero] using hh.small.const_mul A
  filter_upwards [ht,hlim.eventually (gt_mem_nhds hδ)] with n hn hsmall
  refine (measureReal_mono ?_).trans hn
  rintro ω ⟨t,ht,hω⟩
  exact ((div_lt_iff₀ (by unfold population; positivity : 0 < Real.sqrt (population n))).mp
    hsmall).le.trans (hω.trans ((le_sup_recordPredictiveDrift M n ω ht hf bf).trans (le_abs_self _)))

end ParticleReview.Moderate
