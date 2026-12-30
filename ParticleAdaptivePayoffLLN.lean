module

public import ParticleAdaptivePayoffHit
public import ParticleRawStop
public import ParticleAdaptiveMarkedMoments
import all StoppingConsistency

/-! # First strict adaptive payoff hit at fixed tolerance

The signed gap at each completed event uses the exact widths and the
post-replacement live population. Uniform comparison on the event grid
suffices because the deterministic gap decreases strictly through zero.
The random gap can fluctuate and equality continues the run. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.PositivePayoff
variable {d : ℕ} {M : Model d} (g : PositivePayoff d) (A : AdaptiveRule M)
    {δ H t κ : ℝ}

def adaptiveGap (δ : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  g.adaptiveLive A n ω k - δ * A.markedDeadSum n ω k g.value

/-- At an exact event the fluctuation of the signed gap is a linear
combination of the live and completed total fluctuations. -/
theorem adaptiveGap_grid (δ : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    let s := (k : ℝ) / population n
    Real.sqrt (population n) * (g.adaptiveGap A δ n ω k - g.gapCentre M δ s) =
      (1+δ) * (r s * A.markedLiveFluctuation n ω s g.value) -
        δ * A.markedFluctuation n ω s g.value := by
  intro s
  have hs : completed n s = k := completed_grid n k
  have hr : r s = remainingWeight n k := by simp [s,r,remainingWeight,population,neg_div]
  unfold adaptiveGap adaptiveLive gapCentre remainder mean AdaptiveRule.markedLiveFluctuation
    AdaptiveRule.markedFluctuation AdaptiveRule.markedTotal
  simp only [hs,hr]
  ring

/-- A small error on the grid forces the first strict hit into the chosen
neighborhood, even if the gap is not monotone on the row. -/
theorem adaptive_localize (hδ : 0 < δ) (ht : 0 < t) (hH : t < H)
    (heq : g.gapCentre M δ t = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, ∀ ω,
      (∀ k : ℕ, (k:ℝ) / population n ≤ H →
        |g.adaptiveGap A δ n ω k - g.gapCentre M δ (k / population n)| < η) →
      (g.adaptiveIndex A hδ n ω : ℝ) / population n ≤ H ∧
      |(g.adaptiveIndex A hδ n ω : ℝ) / population n - t| < ε := by
  obtain ⟨a,ha,hat⟩ := exists_between (max_lt ht (sub_lt_self t hε))
  obtain ⟨b,htb,hb⟩ := exists_between (lt_min hH (lt_add_of_pos_right t hε))
  obtain ⟨c,htc,hcb⟩ := exists_between htb
  have ha' := (le_max_left _ _).trans_lt ha
  have haε := (le_max_right _ _).trans_lt ha
  have hmono := g.gapCentre_strictAnti M hδ
  have hleft : 0 < g.gapCentre M δ a := heq ▸ hmono ha'.le ht.le hat
  have hright : g.gapCentre M δ c < 0 := heq ▸ hmono ht.le (ht.trans htc).le htc
  let η := min (g.gapCentre M δ a) (-g.gapCentre M δ c)
  refine ⟨η,lt_min hleft (neg_pos.mpr hright),?_⟩
  filter_upwards [NestedSampling.eventually_completed_between (ht.trans htc) hcb] with n hn
  intro ω good
  have hN : 0 < population n := by unfold population; positivity
  let j := completed n b
  let k := g.adaptiveIndex A hδ n ω
  have hj : 0 < (j:ℝ) / population n := (ht.trans htc).trans hn.1
  have hj1 : 1 ≤ j := by
    by_contra! he
    have : j = 0 := by omega
    simp [this] at hj
  have hbH : b ≤ H := hb.le.trans (min_le_left _ _)
  have he := (abs_lt.mp (good j (hn.2.trans hbH))).2
  have hG := hmono.antitoneOn (ht.trans htc).le hj.le hn.1.le
  have hjhit : g.adaptiveLive A n ω j < δ * A.markedDeadSum n ω j g.value := by
    have : η ≤ -g.gapCentre M δ c := min_le_right _ _
    unfold adaptiveGap at he
    linarith
  have hkj : k ≤ j := (g.adaptiveIndex_le_iff A hδ n ω j).mpr ⟨j,⟨hj1,le_rfl⟩,hjhit⟩
  have hkt : (k:ℝ) / population n ≤ b :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hkj) hN.le).trans hn.2
  have hk0 : 0 ≤ (k:ℝ) / population n := by positivity
  have hka : a < (k:ℝ) / population n := by
    by_contra! hle
    have hg := hmono.antitoneOn hk0 ha'.le hle
    have hl := (abs_lt.mp (good k (hkt.trans hbH))).1
    have hhit : g.adaptiveLive A n ω k < δ * A.markedDeadSum n ω k g.value := (g.adaptiveIndex_spec A hδ n ω).2
    have : η ≤ g.gapCentre M δ a := min_le_left _ _
    unfold adaptiveGap at hl
    linarith
  exact ⟨hkt.trans hbH,abs_lt.mpr ⟨by linarith,by linarith [hb.trans_le (min_le_right _ _)]⟩⟩

/-- The same bracket in terms of the marked supremum bound. This form
also controls exceptional events when estimating stopped moments. -/
theorem adaptive_localize_control (hδ : 0 < δ) (ht : 0 < t) (hH : t < H)
    (heq : g.gapCentre M δ t = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, ∀ ω,
      (1+δ) * A.markedControl g.value H n ω < Real.sqrt (population n) * η →
      (g.adaptiveIndex A hδ n ω : ℝ) / population n ≤ H ∧
      |(g.adaptiveIndex A hδ n ω : ℝ) / population n - t| < ε := by
  obtain ⟨η,hη,hlocal⟩ := g.adaptive_localize A hδ ht hH heq hε
  refine ⟨η,hη,?_⟩
  filter_upwards [hlocal] with n hn
  intro ω h
  exact hn ω fun k hk => lt_of_mul_lt_mul_left
    ((A.marked_gap_le_control g.bounded hδ.le n ω k hk).trans_lt h) (Real.sqrt_nonneg _)

variable {A}

/-- Uniform comparison of the actual signed payoff gap on the completed
grid, for either adaptive rule at a fixed tolerance. -/
theorem adaptiveGap_lln (hκ : 0 < κ) (hA : A = rawRule M κ ∨ A = rawOracleRule M κ)
    (hδ : 0 < δ) (hH : 0 ≤ H) :
    GridLLN M (g.adaptiveGap A δ) (g.gapCentre M δ) H := by
  intro ε hε
  have hpos : 0 < 1 + δ := by positivity
  have h := raw_markedControl_prob M hκ hH hA g.measurable g.bounded (div_pos hε hpos)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
  intro n
  apply measure_mono
  rintro ω ⟨k,hk,he⟩
  change Real.sqrt (population n) * (ε / (1+δ)) ≤ A.markedControl g.value H n ω
  rw [← mul_div_assoc,div_le_iff₀' hpos]
  exact (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)).trans
    (A.marked_gap_le_control g.bounded hδ.le n ω k hk)

/-- Consistency of the uncapped first strict post-replacement payoff hit
in units of population, for either raw rule. -/
theorem adaptiveIndex_lln (hκ : 0 < κ) (hA : A = rawRule M κ ∨ A = rawOracleRule M κ)
    (hδ : 0 < δ) (ht : 0 < t) (heq : g.gapCentre M δ t = 0) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(g.adaptiveIndex A hδ n ω : ℝ) / population n - t|}) atTop (𝓝 0) := by
  obtain ⟨η,hη,hlocal⟩ := g.adaptive_localize A hδ ht (lt_add_one t) heq hε
  have hgap := g.adaptiveGap_lln hκ hA hδ (ht.trans (lt_add_one t)).le η hη
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgap
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hlocal] with n hn
  apply measure_mono
  intro ω hbad
  by_contra hgood
  exact (hn ω fun k hk => lt_of_not_ge fun he => hgood ⟨k,hk,he⟩).2.not_ge hbad

end ParticleReview.PositivePayoff
