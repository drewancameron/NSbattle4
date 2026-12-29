module

public import ParticleShrinkingLaw

/-! # A logarithmic upper horizon for the stopped cloud

When the negative log tolerance grows at most as b times log population,
any strictly larger coefficient leaves a diverging time margin. A stop
beyond that horizon therefore entails a fixed error in the centered clock. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d}

/-- All polynomial orders are available for the probability of exceeding
the completed grid index at the larger logarithmic horizon. -/
theorem stop_log_bound (S : RefreshSchedule M) (hrev : S.Reversible)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    {b c : ℝ} (hbc : b < c)
    (hl : ∀ᶠ n in atTop, -Real.log (δ n) ≤ b * Real.log (population n))
    (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | completed n (c * Real.log (population n)) <
        S.stopIndex n ω (δ n)} ≤ C / Real.sqrt (population n)^p := by
  obtain ⟨η,hη,hu⟩ := uniform_bound S hrev (show (0 : ℝ) < 1 from one_pos)
  obtain ⟨C,hC,h⟩ := hu p hp
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hgap : Tendsto (fun n => (c - b) * Real.log (population n)) atTop atTop :=
    (Real.tendsto_log_atTop.comp hN).const_mul_atTop (sub_pos.mpr hbc)
  refine ⟨C,hC,?_⟩
  filter_upwards [h, hd.eventually_lt_const hη, hl,
    hgap.eventually (eventually_ge_atTop (1 - Real.log M.evidence))] with n hn hs hb hg
  refine le_trans (measureReal_mono ?_) hn
  intro ω hω
  let k := S.stopIndex n ω (δ n)
  have hk : completed n (c * Real.log (population n)) + 1 ≤ k := hω
  have ht : c * Real.log (population n) < (k : ℝ) / population n := by
    rw [lt_div_iff₀ (by unfold population; positivity), mul_comm]
    exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hk)
  refine ⟨δ n,hδ n,hs,Or.inr (Or.inl ?_)⟩
  change 1 ≤ |(k : ℝ) / population n + Real.log (δ n) + Real.log M.evidence|
  apply le_trans _ (le_abs_self _)
  linarith only [ht,hb,hg]

end ParticleReview.Shrinking
