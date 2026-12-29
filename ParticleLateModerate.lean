module

public import ParticleShrinkingFamily

/-! # Founder families at moderate deviation scales

The probability that any historical or live family reaches ε√N h
through a fixed horizon is super-exponentially small at speed h²,
whenever h diverges and h/√N tends to zero. Family identity follows
the survivor even when a proposal is accepted.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {h : ℕ → ℝ} {ε H L c : ℝ}

private theorem moderate_power (hc : 0 < c) (hh : Tendsto h atTop atTop) :
    ∀ᶠ n in atTop, ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ c * Real.sqrt (population n) * h n ∧
      population n / (2:ℝ)^q ≤
        Real.exp (-(c * Real.log 2 / 2) * Real.sqrt (population n) * h n) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc' : 0 < c * Real.log 2 / 2 := by positivity
  filter_upwards [hh.eventually (eventually_ge_atTop (1/c)),
    hh.eventually (eventually_ge_atTop ((2+Real.log 2)/(c * Real.log 2 / 2)))] with n hn hL
  let N := population n
  let R := Real.sqrt N
  let x := c * R * h n
  have hN : 0 < N := by unfold N population; positivity
  have hR : 1 ≤ R := Real.one_le_sqrt.mpr
    (by unfold N population; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hR0 : 0 < R := one_pos.trans_le hR
  have hx : 1 ≤ x := by
    have h1 := (div_le_iff₀ hc).mp hn
    unfold x
    nlinarith only [hR, h1, mul_le_mul_of_nonneg_right h1 hR0.le]
  have hq : (0:ℕ) < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  refine ⟨⌊x⌋₊,hq,Nat.floor_le (zero_le_one.trans hx),?_⟩
  have hlog : Real.log N ≤ 2*R := by
    have ht := Real.log_le_sub_one_of_pos hR0
    unfold R at *
    rw [Real.log_sqrt hN.le] at ht
    linarith
  have hm : Real.log N + Real.log 2 ≤ (c * Real.log 2 / 2) * R * h n := by
    have ht := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc').mp hL) hR0.le
    linarith only [hlog,ht,le_mul_of_one_le_right h2.le hR]
  rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^⌊x⌋₊)]
  change N ≤ _
  rw [← Real.exp_log hN]
  rw [show (2:ℝ)^⌊x⌋₊ = Real.exp ((⌊x⌋₊:ℝ) * Real.log 2) by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)],← Real.exp_add,Real.exp_le_exp]
  have ht := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one x).le h2.le
  change Real.log N ≤ -(c * Real.log 2 / 2) * R * h n + _
  unfold x at ht ⊢
  linarith only [hm,ht]

variable (S : RefreshSchedule M)

/-- The historical count has an exponential bound at scale √N h,
even without the moderate upper bound on h. -/
theorem family_root_exponential (hH : 0 ≤ H) (hε : 0 < ε) (hh : Tendsto h atTop atTop) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | ∃ j ≤ completed n H, ∃ i,
        ε * Real.sqrt (population n) * h n ≤ familyRecordCount S n j i ω} ≤
      Real.exp (-b * Real.sqrt (population n) * h n) := by
  let c := ε / (2*Real.exp (2*H))
  have hc : 0 < c := by unfold c; positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c * Real.log 2 / 2,by positivity,?_⟩
  filter_upwards [moderate_power hc hh] with n hn
  obtain ⟨q,hq,hq',ht⟩ := hn
  let k := completed n H
  have hm : (k:ℝ) / (n+1:ℝ) ≤ 2*H := by
    rw [div_le_iff₀ (by positivity)]
    have hk : (k:ℝ) ≤ population n * H := Nat.floor_le (by unfold population; positivity)
    unfold population at hk
    linarith only [hk,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hH]
  have hw : 2 * q * Real.exp ((k:ℝ) / (n+1:ℝ)) ≤ ε * Real.sqrt (population n) * h n := by
    calc
      _ ≤ 2 * q * Real.exp (2*H) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr hm) (by positivity)
      _ ≤ 2 * (c * Real.sqrt (population n) * h n) * Real.exp (2*H) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq' zero_le_two) (Real.exp_pos _).le
      _ = _ := by unfold c; field_simp
  refine le_trans (measureReal_mono ?_) ((family_exponential_bound S n k hq).trans ht)
  rintro ω ⟨j,hj,i,hi⟩
  exact ⟨j,hj,i,hw.trans hi⟩

/-- Uniform over the initial labels and every completed event up to H. -/
theorem family_moderate (hH : 0 ≤ H) (hε : 0 < ε) (hh : Tendsto h atTop atTop)
    (hs : Tendsto (fun n => h n / Real.sqrt (population n)) atTop (𝓝 0)) (hL : 0 < L) :
    ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω | ∃ j ≤ completed n H, ∃ i,
      ε * Real.sqrt (population n) * h n ≤ familyRecordCount S n j i ω} ≤
      Real.exp (-L * h n ^ 2) := by
  obtain ⟨b,hb,ht⟩ := family_root_exponential S hH hε hh
  filter_upwards [ht,hs.eventually_lt_const (div_pos hb hL),
    hh.eventually (eventually_ge_atTop 0)] with n hn hu hp
  have hs' : 0 < Real.sqrt (population n) := by unfold population; positivity
  apply hn.trans
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right ((div_lt_div_iff₀ hs' hL).mp hu).le hp]

theorem family_live_moderate (hH : 0 ≤ H) (hε : 0 < ε) (hh : Tendsto h atTop atTop)
    (hs : Tendsto (fun n => h n / Real.sqrt (population n)) atTop (𝓝 0)) (hL : 0 < L) :
    ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω | ∃ j ≤ completed n H, ∃ i,
      ε * Real.sqrt (population n) * h n ≤ familyLiveCount S n j i ω} ≤
      Real.exp (-L * h n ^ 2) := by
  filter_upwards [family_moderate S hH hε hh hs hL] with n hn
  refine le_trans (measureReal_mono ?_) hn
  rintro ω ⟨j,hj,i,hi⟩
  exact ⟨j,hj,i,hi.trans (familyLiveCount_le_record S n j i ω)⟩

end ParticleReview.Shrinking
