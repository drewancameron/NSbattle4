module

public import ParticleAdaptiveZeroDeadline
public import ParticleAdaptivePayoffLLN
import RecordCutSupBounds

/-! # First strict hits from record and moving-cut moments alone

Nothing about the adaptive rule enters except `RecordCutMoments`. The
results give consistency of the first strict post-replacement index for a
bounded nonnegative Borel mark with zero reported on a miss, the vanishing
miss probability, the finite deadline search and the positive payoff stop.
The marked control dominates the gap on the completed grid, so the
deterministic brackets around the fluid crossing localize the hit. No
monotonicity of the random gap is used and equality continues the run. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (A : AdaptiveRule M) {δ H t B : ℝ} {f : Point d → ℝ}

/-- An event excluded on each late row by a small marked control has
vanishing probability. Only record and moving-cut moments at the horizon
enter. -/
theorem menu_control_prob (hH : 0 ≤ H) (hrec : A.RecordCutMoments H)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hδ : 0 < δ) {η : ℝ} (hη : 0 < η)
    (F : ∀ n, Set (Noise M.toSamplerData n))
    (hF : ∀ᶠ n in atTop, ∀ ω,
      (1+δ) * A.markedControl f H n ω < Real.sqrt (population n) * η → ω ∉ F n) :
    Tendsto (fun n => runLaw M.toSamplerData n (F n)) atTop (𝓝 0) := by
  have hp : 0 < 1+δ := by positivity
  have h := A.markedControl_prob hH hrec hf hb (div_pos hη hp)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hF] with n hn
  apply measure_mono
  intro ω hω
  change Real.sqrt (population n) * (η / (1+δ)) ≤ A.markedControl f H n ω
  rw [← mul_div_assoc, div_le_iff₀' hp]
  by_contra! hsmall
  exact hn ω hsmall hω

/-- The same event is smaller than every inverse power of the population. -/
theorem menu_control_rate (hH : 0 ≤ H) (hrec : A.RecordCutMoments H)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hδ : 0 < δ) {η : ℝ} (hη : 0 < η)
    (F : ∀ n, Set (Noise M.toSamplerData n))
    (hF : ∀ᶠ n in atTop, ∀ ω,
      (1+δ) * A.markedControl f H n ω < Real.sqrt (population n) * η → ω ∉ F n)
    (p : ℕ) :
    Tendsto (fun n => population n ^ p * (runLaw M.toSamplerData n).real (F n))
      atTop (𝓝 0) := by
  have hp1 : 0 < 1+δ := by positivity
  let a := η / (1+δ)
  have ha : 0 < a := div_pos hη hp1
  let q := 2*(p+1)
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨K,_,hK⟩ := A.markedControl_moments hH hrec hf hb q hq
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hN.const_div_atTop (K^q / a^q))
  · exact Eventually.of_forall fun n => mul_nonneg
      (pow_nonneg (by unfold population; positivity) _) measureReal_nonneg
  filter_upwards [hF] with n hn
  have hpop : 0 < population n := by unfold population; positivity
  have hn' : ∀ ω ∈ F n, Real.sqrt (population n) * a ≤ A.markedControl f H n ω := by
    intro ω hω
    change Real.sqrt (population n) * (η / (1+δ)) ≤ A.markedControl f H n ω
    rw [← mul_div_assoc, div_le_iff₀' hp1]
    by_contra! hsmall
    exact hn ω hsmall hω
  obtain ⟨hi,hi'⟩ := integral_nonneg_pow_bound hq
    (A.markedControl_nonneg f H n) (hK n).1 (hK n).2
  let b := Real.sqrt (population n)*a
  have htail := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω =>
    pow_nonneg (A.markedControl_nonneg f H n ω) q) hi (b^q)
  have hb' : 0 ≤ b := by unfold b; positivity
  have ht : b^q * (runLaw M.toSamplerData n).real (F n) ≤ K^q :=
    (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω =>
      pow_le_pow_left₀ hb' (hn' ω hω) q) (pow_nonneg hb' q)).trans (htail.trans hi')
  have he : b^q = (population n)^p * population n * a^q := by
    unfold b
    rw [mul_pow]
    congr 1
    rw [show q = 2*(p+1) from rfl, pow_mul, Real.sq_sqrt hpop.le, pow_succ]
  rw [le_div_iff₀ hpop, le_div_iff₀ (pow_pos ha q)]
  rw [he] at ht
  exact le_trans (le_of_eq (by ring)) ht

/-! ## Nonnegative marks with zero reported on a miss -/

/-- Index consistency for any rule with record and moving-cut moments on
every horizon. The index is zero on a stream without a strict hit. -/
theorem menuZeroIndex_lln (hm : ∀ H : ℝ, 0 ≤ H → A.RecordCutMoments H)
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hb : ∀ x, |f x| ≤ B)
    (hδ : 0 < δ) (ht : 0 < t) (_heq : zeroGapCentre M f δ t = 0)
    (hl : ∀ s, 0 ≤ s → s < t → 0 < zeroGapCentre M f δ s)
    (hr : ∀ s, t < s → zeroGapCentre M f δ s < 0) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(A.zeroIndex f δ n ω : ℝ) / population n - t|}) atTop (𝓝 0) := by
  have hH : 0 ≤ t+1 := by linarith
  obtain ⟨η,hη,hlocal⟩ := A.zero_localize_control hf h0 hb hδ ht (lt_add_one t) hl hr hε
  exact A.menu_control_prob hH (hm _ hH) hf hb hδ hη _
    (hlocal.mono fun n hn ω h => (hn ω h).2.2.not_ge)

/-- A stream without a strict hit has asymptotically zero probability. -/
theorem menuZeroMiss_prob (hm : ∀ H : ℝ, 0 ≤ H → A.RecordCutMoments H)
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hb : ∀ x, |f x| ≤ B)
    (hδ : 0 < δ) (ht : 0 < t) (heq : zeroGapCentre M f δ t = 0)
    (hl : ∀ s, 0 ≤ s → s < t → 0 < zeroGapCentre M f δ s)
    (hr : ∀ s, t < s → zeroGapCentre M f δ s < 0) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ¬ A.zeroHit f δ n ω})
      atTop (𝓝 0) := by
  have h := A.menuZeroIndex_lln hm hf h0 hb hδ ht heq hl hr t ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
  intro n
  apply measure_mono
  intro ω hw
  have hk : A.zeroIndex f δ n ω = 0 := A.zeroIndex_of_not_hit hw
  simp [hk, abs_of_pos ht]

/-- Any event that fails once the deadline search returns the uncapped
index near the crossing. Moments are needed at the deadline horizon only. -/
theorem menuZeroDeadline_rate (hrec : A.RecordCutMoments H)
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hb : ∀ x, |f x| ≤ B)
    (hδ : 0 < δ) (ht : 0 < t)
    (hl : ∀ s, 0 ≤ s → s < t → 0 < zeroGapCentre M f δ s)
    (hr : ∀ s, t < s → zeroGapCentre M f δ s < 0) (htH : t < H)
    {ε : ℝ} (hε : 0 < ε) (F : ∀ n, Set (Noise M.toSamplerData n))
    (hF : ∀ n ω, 1 ≤ A.zeroDeadline f δ H n ω →
      A.zeroDeadline f δ H n ω = A.zeroIndex f δ n ω →
      |(A.zeroDeadline f δ H n ω : ℝ) / population n - t| < ε → ω ∉ F n) (p : ℕ) :
    Tendsto (fun n => population n ^ p * (runLaw M.toSamplerData n).real (F n))
      atTop (𝓝 0) := by
  obtain ⟨η,hη,hlocal⟩ := A.zero_localize_control hf h0 hb hδ ht htH hl hr hε
  apply A.menu_control_rate (ht.trans htH).le hrec hf hb hδ hη F _ p
  filter_upwards [hlocal] with n hn
  intro ω hsmall
  obtain ⟨hhit,hH,hnear⟩ := hn ω hsmall
  have hle : A.zeroIndex f δ n ω ≤ completed n H := by
    calc
      _ = completed n ((A.zeroIndex f δ n ω : ℝ) / population n) := (completed_grid _ _).symm
      _ ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left hH
        (by unfold population; positivity))
  have he : A.zeroDeadline f δ H n ω = A.zeroIndex f δ n ω := ite_eq_left hle
  exact hF n ω (he.symm ▸ (A.zeroIndex_spec hhit).1) he (by rw [he]; exact hnear)

section Deadline
variable (hrec : A.RecordCutMoments H)
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hb : ∀ x, |f x| ≤ B)
    (hδ : 0 < δ) (ht : 0 < t) (heq : zeroGapCentre M f δ t = 0)
    (hl : ∀ s, 0 ≤ s → s < t → 0 < zeroGapCentre M f δ s)
    (hr : ∀ s, t < s → zeroGapCentre M f δ s < 0) (htH : t < H)

include hrec hf h0 hb hδ ht heq hl hr htH

/-- A miss by the deadline, including a first hit only after it. -/
theorem menuZeroDeadline_miss_rate (p : ℕ) :
    Tendsto (fun n => population n ^ p * (runLaw M.toSamplerData n).real
      {ω | A.zeroDeadline f δ H n ω = 0}) atTop (𝓝 0) :=
  have _ := heq
  A.menuZeroDeadline_rate hrec hf h0 hb hδ ht hl hr htH zero_lt_one _
    (fun _ _ h _ _ => Nat.ne_of_gt h) p

theorem menuZeroDeadline_ne_rate (p : ℕ) :
    Tendsto (fun n => population n ^ p * (runLaw M.toSamplerData n).real
      {ω | A.zeroDeadline f δ H n ω ≠ A.zeroIndex f δ n ω}) atTop (𝓝 0) :=
  have _ := heq
  A.menuZeroDeadline_rate hrec hf h0 hb hδ ht hl hr htH zero_lt_one _
    (fun _ _ _ h _ => not_ne_iff.mpr h) p

theorem menuZeroDeadline_deviation_rate (ε : ℝ) (hε : 0 < ε) (p : ℕ) :
    Tendsto (fun n => population n ^ p * (runLaw M.toSamplerData n).real
      {ω | ε ≤ |(A.zeroDeadline f δ H n ω : ℝ) / population n - t|}) atTop (𝓝 0) :=
  have _ := heq
  A.menuZeroDeadline_rate hrec hf h0 hb hδ ht hl hr htH hε _
    (fun _ _ _ _ h => h.not_ge) p

theorem menuZeroDeadline_miss_prob :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | A.zeroDeadline f δ H n ω = 0})
      atTop (𝓝 0) := by
  simpa [ofReal_measureReal] using ENNReal.tendsto_ofReal
    (A.menuZeroDeadline_miss_rate hrec hf h0 hb hδ ht heq hl hr htH 0)

theorem menuZeroDeadline_ne_prob :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | A.zeroDeadline f δ H n ω ≠ A.zeroIndex f δ n ω}) atTop (𝓝 0) := by
  simpa [ofReal_measureReal] using ENNReal.tendsto_ofReal
    (A.menuZeroDeadline_ne_rate hrec hf h0 hb hδ ht heq hl hr htH 0)

/-- Consistency of the index reported by the finite search, for every
deadline strictly beyond the crossing. -/
theorem menuZeroDeadline_lln (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(A.zeroDeadline f δ H n ω : ℝ) / population n - t|}) atTop (𝓝 0) := by
  simpa [ofReal_measureReal] using ENNReal.tendsto_ofReal
    (A.menuZeroDeadline_deviation_rate hrec hf h0 hb hδ ht heq hl hr htH ε hε 0)

end Deadline

/-! ## Positive payoffs -/

/-- Consistency of the uncapped first strict post-replacement payoff hit
in units of population. A positive payoff has a hit on every stream. -/
theorem menuAdaptiveIndex_lln (hm : ∀ H : ℝ, 0 ≤ H → A.RecordCutMoments H)
    (g : PositivePayoff d) (hδ : 0 < δ) (ht : 0 < t)
    (heq : g.gapCentre M δ t = 0) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(g.adaptiveIndex A hδ n ω : ℝ) / population n - t|}) atTop (𝓝 0) := by
  have hH : 0 ≤ t+1 := by linarith
  obtain ⟨η,hη,hlocal⟩ := g.adaptive_localize_control A hδ ht (lt_add_one t) heq hε
  exact A.menu_control_prob hH (hm _ hH) g.measurable g.bounded hδ hη _
    (hlocal.mono fun n hn ω h => (hn ω h).2.not_ge)

/-- Any event that fails once the payoff index lies in the completed grid
of the horizon and near the crossing. -/
theorem menuAdaptiveIndex_rate (hrec : A.RecordCutMoments H)
    (g : PositivePayoff d) (hδ : 0 < δ) (ht : 0 < t)
    (heq : g.gapCentre M δ t = 0) (htH : t < H) {ε : ℝ} (hε : 0 < ε)
    (F : ∀ n, Set (Noise M.toSamplerData n))
    (hF : ∀ n ω, g.adaptiveIndex A hδ n ω ≤ completed n H →
      |(g.adaptiveIndex A hδ n ω : ℝ) / population n - t| < ε → ω ∉ F n) (p : ℕ) :
    Tendsto (fun n => population n ^ p * (runLaw M.toSamplerData n).real (F n))
      atTop (𝓝 0) := by
  obtain ⟨η,hη,hlocal⟩ := g.adaptive_localize_control A hδ ht htH heq hε
  apply A.menu_control_rate (ht.trans htH).le hrec g.measurable g.bounded hδ hη F _ p
  filter_upwards [hlocal] with n hn
  intro ω hsmall
  obtain ⟨hH,hnear⟩ := hn ω hsmall
  refine hF n ω ?_ hnear
  calc
    _ = completed n ((g.adaptiveIndex A hδ n ω : ℝ) / population n) :=
      (completed_grid _ _).symm
    _ ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left hH
      (by unfold population; positivity))

/-- The payoff hit comes after a deadline beyond the crossing with
probability smaller than every inverse population power. -/
theorem menuAdaptiveIndex_late_rate (hrec : A.RecordCutMoments H)
    (g : PositivePayoff d) (hδ : 0 < δ) (ht : 0 < t)
    (heq : g.gapCentre M δ t = 0) (htH : t < H) (p : ℕ) :
    Tendsto (fun n => population n ^ p * (runLaw M.toSamplerData n).real
      {ω | completed n H < g.adaptiveIndex A hδ n ω}) atTop (𝓝 0) :=
  A.menuAdaptiveIndex_rate hrec g hδ ht heq htH zero_lt_one _
    (fun _ _ h _ => h.not_gt) p

theorem menuAdaptiveIndex_deviation_rate (hrec : A.RecordCutMoments H)
    (g : PositivePayoff d) (hδ : 0 < δ) (ht : 0 < t)
    (heq : g.gapCentre M δ t = 0) (htH : t < H) (ε : ℝ) (hε : 0 < ε) (p : ℕ) :
    Tendsto (fun n => population n ^ p * (runLaw M.toSamplerData n).real
      {ω | ε ≤ |(g.adaptiveIndex A hδ n ω : ℝ) / population n - t|}) atTop (𝓝 0) :=
  A.menuAdaptiveIndex_rate hrec g hδ ht heq htH hε _ (fun _ _ _ h => h.not_ge) p

theorem menuAdaptiveIndex_late_prob (hrec : A.RecordCutMoments H)
    (g : PositivePayoff d) (hδ : 0 < δ) (ht : 0 < t)
    (heq : g.gapCentre M δ t = 0) (htH : t < H) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | completed n H < g.adaptiveIndex A hδ n ω}) atTop (𝓝 0) := by
  simpa [ofReal_measureReal] using ENNReal.tendsto_ofReal
    (A.menuAdaptiveIndex_late_rate hrec g hδ ht heq htH 0)

end ParticleReview.AdaptiveRule
