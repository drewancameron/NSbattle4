module

public import ParticleAdaptiveZeroHit
public import ParticleAdaptiveZeroCrossing
public import ParticleAdaptiveMarkedMoments
public import ParticleRawStop
import all StoppingConsistency

/-! # Localization of the adaptive first strict hit with a nonnegative payoff

There need not be a hit on every stream. Uniform control on the completed
grid forces a strict hit between two deterministic brackets around the fluid
crossing. This excludes the fallback on the same event that localizes the
index. No monotonicity of the random gap is used. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (A : AdaptiveRule M)
    {δ H t κ B : ℝ} {f : Point d → ℝ}

theorem zeroGap_lln (hκ : 0 < κ) (hA : A = rawRule M κ ∨ A = rawOracleRule M κ)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hδ : 0 < δ) (hH : 0 ≤ H) :
    GridLLN M (A.zeroGap f δ) (zeroGapCentre M f δ) H := by
  intro ε hε
  have hpos : 0 < 1 + δ := by positivity
  have h := raw_markedControl_prob M hκ hH hA hf hb (div_pos hε hpos)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
  intro n
  apply measure_mono
  rintro ω ⟨k,hk,he⟩
  change Real.sqrt (population n) * (ε / (1+δ)) ≤ A.markedControl f H n ω
  rw [← mul_div_assoc,div_le_iff₀' hpos]
  exact (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)).trans
    (A.marked_gap_le_control hb hδ.le n ω k hk)

/-- A negative grid value after the crossing supplies the hit. Every
earlier hit must already be to the right of the lower bracket. -/
theorem zero_localize (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hb : ∀ x, |f x| ≤ B)
    (hδ : 0 < δ) (ht : 0 < t) (htH : t < H)
    (hl : ∀ s, 0 ≤ s → s < t → 0 < zeroGapCentre M f δ s)
    (hr : ∀ s, t < s → zeroGapCentre M f δ s < 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, ∀ ω,
      (∀ k : ℕ, (k:ℝ) / population n ≤ H →
        |A.zeroGap f δ n ω k - zeroGapCentre M f δ (k / population n)| < η) →
      A.zeroHit f δ n ω ∧ (A.zeroIndex f δ n ω : ℝ) / population n ≤ H ∧
      |(A.zeroIndex f δ n ω : ℝ) / population n - t| < ε := by
  obtain ⟨a,ha,hat⟩ := exists_between (max_lt ht (sub_lt_self t hε))
  obtain ⟨b,htb,hb'⟩ := exists_between (lt_min htH (lt_add_of_pos_right t hε))
  obtain ⟨c,htc,hcb⟩ := exists_between htb
  have ha' := (le_max_left _ _).trans_lt ha
  have haε := (le_max_right _ _).trans_lt ha
  have hmono := zeroGap_antitone M hf h0 hb hδ
  let η := min (zeroGapCentre M f δ a) (-zeroGapCentre M f δ c)
  refine ⟨η,lt_min (hl a ha'.le hat) (neg_pos.mpr (hr c htc)),?_⟩
  filter_upwards [NestedSampling.eventually_completed_between (ht.trans htc) hcb] with n hn
  intro ω good
  have hN : 0 < population n := by unfold population; positivity
  let j := completed n b
  let k := A.zeroIndex f δ n ω
  have hj : 0 < (j:ℝ) / population n := (ht.trans htc).trans hn.1
  have hj1 : 1 ≤ j := by
    by_contra! he
    have : j = 0 := by omega
    simp [this] at hj
  have hbH : b ≤ H := hb'.le.trans (min_le_left _ _)
  have he := (abs_lt.mp (good j (hn.2.trans hbH))).2
  have hG := hmono (ht.trans htc).le hj.le hn.1.le
  have hjhit : A.zeroGap f δ n ω j < 0 := by
    have : η ≤ -zeroGapCentre M f δ c := min_le_right _ _
    linarith
  have hhit : A.zeroHit f δ n ω := ⟨j,hj1,hjhit⟩
  have hkj : k ≤ j := A.zeroIndex_le_of_hit hj1 hjhit
  have hkt : (k:ℝ) / population n ≤ b :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hkj) hN.le).trans hn.2
  have hk0 : 0 ≤ (k:ℝ) / population n := by positivity
  have hka : a < (k:ℝ) / population n := by
    by_contra! hle
    have hg := hmono hk0 ha'.le hle
    have he' := (abs_lt.mp (good k (hkt.trans hbH))).1
    have hk : A.zeroGap f δ n ω k < 0 := (A.zeroIndex_spec hhit).2
    have : η ≤ zeroGapCentre M f δ a := min_le_left _ _
    linarith
  exact ⟨hhit,hkt.trans hbH,abs_lt.mpr ⟨by linarith,by linarith [hb'.trans_le (min_le_right _ _)]⟩⟩

theorem zero_localize_control (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hb : ∀ x, |f x| ≤ B)
    (hδ : 0 < δ) (ht : 0 < t) (htH : t < H)
    (hl : ∀ s, 0 ≤ s → s < t → 0 < zeroGapCentre M f δ s)
    (hr : ∀ s, t < s → zeroGapCentre M f δ s < 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, ∀ ω,
      (1+δ) * A.markedControl f H n ω < Real.sqrt (population n) * η →
      A.zeroHit f δ n ω ∧ (A.zeroIndex f δ n ω : ℝ) / population n ≤ H ∧
      |(A.zeroIndex f δ n ω : ℝ) / population n - t| < ε := by
  obtain ⟨η,hη,hlocal⟩ := A.zero_localize hf h0 hb hδ ht htH hl hr hε
  refine ⟨η,hη,?_⟩
  filter_upwards [hlocal] with n hn
  intro ω h
  exact hn ω fun k hk => lt_of_mul_lt_mul_left
    ((A.marked_gap_le_control hb hδ.le n ω k hk).trans_lt h) (Real.sqrt_nonneg _)

/-- Index consistency with zero returned on a miss. Only strict signs
away from the crossing enter the localization argument. -/
theorem zeroIndex_lln (hκ : 0 < κ) (hA : A = rawRule M κ ∨ A = rawOracleRule M κ)
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hb : ∀ x, |f x| ≤ B)
    (hδ : 0 < δ) (ht : 0 < t) (_heq : zeroGapCentre M f δ t = 0)
    (hl : ∀ s, 0 ≤ s → s < t → 0 < zeroGapCentre M f δ s)
    (hr : ∀ s, t < s → zeroGapCentre M f δ s < 0) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(A.zeroIndex f δ n ω : ℝ) / population n - t|}) atTop (𝓝 0) := by
  obtain ⟨η,hη,hlocal⟩ := A.zero_localize hf h0 hb hδ ht (lt_add_one t) hl hr hε
  have hgap := A.zeroGap_lln hκ hA hf hb hδ (ht.trans (lt_add_one t)).le η hη
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgap
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hlocal] with n hn
  apply measure_mono
  intro ω hbad
  by_contra hgood
  exact (hn ω fun k hk => lt_of_not_ge fun he => hgood ⟨k,hk,he⟩).2.2.not_ge hbad

/-- A miss has asymptotically zero probability on either raw rule. -/
theorem zeroMiss_prob (hκ : 0 < κ) (hA : A = rawRule M κ ∨ A = rawOracleRule M κ)
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hb : ∀ x, |f x| ≤ B)
    (hδ : 0 < δ) (ht : 0 < t) (heq : zeroGapCentre M f δ t = 0)
    (hl : ∀ s, 0 ≤ s → s < t → 0 < zeroGapCentre M f δ s)
    (hr : ∀ s, t < s → zeroGapCentre M f δ s < 0) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ¬ A.zeroHit f δ n ω})
      atTop (𝓝 0) := by
  have h := A.zeroIndex_lln hκ hA hf h0 hb hδ ht heq hl hr t ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
  intro n
  apply measure_mono
  intro ω hw
  have hk : A.zeroIndex f δ n ω = 0 := A.zeroIndex_of_not_hit hw
  simp [hk, abs_of_pos ht]

end ParticleReview.AdaptiveRule
