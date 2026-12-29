module

public import ParticleShrinkingFamily
public import ParticleShrinkingFamilyPower
public import ParticleShrinkingFamilyHorizon

/-! # Initial families at tolerances above the logarithmic scale

For each prescribed tail order, a constant times log N divided by δ
bounds even the cumulative records of every initial family up to the
strict stop, with high probability. The constants are uniform over fixed
choices of δ in the stated range on each row. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- The constants precede the tolerance. The probability concerns one
choice of tolerance on the row and all its events and families. -/
theorem stopped_family_rate (hrev : S.Reversible) (p : ℕ) (hp : 0 < p) :
    ∃ η A C : ℝ, 0 < η ∧ 0 < A ∧ 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ δ : ℝ, 0 < δ → δ < η → 1 ≤ δ * population n →
      (runLaw M.toSamplerData n).real {ω | ∃ j ≤ S.stopIndex n ω δ,
        ∃ a, A * Real.log (population n) / δ ≤ familyRecordCount S n j a ω} ≤
      C / Real.sqrt (population n)^p := by
  obtain ⟨η,hη,h⟩ := uniform_bound S hrev one_pos
  obtain ⟨C,hC,hc⟩ := h p hp
  obtain ⟨A,hA,ha⟩ := family_power p
  let B := 1 + |Real.log M.evidence|
  have hb : 0 ≤ B := by unfold B; positivity
  let D := 2 * A * Real.exp (2*B+1)
  refine ⟨min η 1,D,C+1,lt_min hη one_pos,by unfold D; positivity,by positivity,?_⟩
  filter_upwards [hc] with n hn
  intro δ hd hs hδ
  obtain ⟨q,hq,hqA,hqN⟩ := ha n
  let k := completed n (B - Real.log δ)
  have htime := family_horizon n hb hd hδ (lt_min_iff.mp hs).2.le
  have hx : 2 * q * Real.exp ((k:ℝ) / (n+1:ℝ)) ≤ D * Real.log (population n) / δ := by
    calc
      _ ≤ 2 * (A * Real.log (population n)) * (Real.exp (2*B+1) / δ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hqA (by norm_num)) htime
          (Real.exp_pos _).le (mul_nonneg (by norm_num) ((Nat.cast_nonneg _).trans hqA))
      _ = _ := by unfold D; ring
  rw [add_div]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add hn ((family_exponential_bound S n k hq).trans hqN)))
  rintro ω ⟨j,hj,a,hbig⟩
  by_cases hjk : j ≤ k
  · exact Or.inr ⟨j,hjk,a,hx.trans hbig⟩
  · have hk : k + 1 ≤ S.stopIndex n ω δ := (Nat.lt_of_not_ge hjk).trans_le hj
    have hu : B - Real.log δ < (S.stopIndex n ω δ : ℝ) / population n := by
      rw [lt_div_iff₀ (by unfold population; positivity), mul_comm]
      exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hk)
    refine Or.inl ⟨δ,hd,(lt_min_iff.mp hs).1,Or.inr (Or.inl ?_)⟩
    apply le_trans _ (le_abs_self _)
    unfold B at hu
    linarith only [hu, neg_le_abs (Real.log M.evidence)]

/-- If log N / (N δ) tends to zero, the largest live fraction over the
entire stopped history vanishes in probability at every polynomial order
for fixed accuracy. -/
theorem stopped_family_sublinear (hrev : S.Reversible) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hl : Tendsto (fun n => Real.log (population n) / (δ n * population n)) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | ∃ j ≤ S.stopIndex n ω (δ n),
        ∃ a, ε * population n ≤ familyLiveCount S n j a ω} ≤
      C / Real.sqrt (population n)^p := by
  obtain ⟨η,A,C,hη,_,hC,hh⟩ := stopped_family_rate S hrev p hp
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have ha := hl.const_mul A
  rw [mul_zero] at ha
  refine ⟨C,hC,?_⟩
  filter_upwards [hh, hd.eventually_lt_const hη, ha.eventually_lt_const he,
    hl.eventually_lt_const one_pos, (Real.tendsto_log_atTop.comp hN).eventually
      (eventually_ge_atTop 1)] with n hn hs ht hsmall hlog
  have hn0 : 0 < population n := by unfold population; positivity
  have hd0 := mul_pos (hδ n) hn0
  have hlarge : 1 ≤ δ n * population n := hlog.trans ((div_lt_one hd0).mp hsmall).le
  have hx : A * Real.log (population n) / δ n ≤ ε * population n := by
    rw [← mul_div_assoc] at ht
    rw [div_le_iff₀ (hδ n)]
    exact ((div_lt_iff₀ hd0).mp ht).le.trans_eq (by ring)
  refine le_trans (measureReal_mono ?_) (hn (δ n) (hδ n) hs hlarge)
  rintro ω ⟨j,hj,a,hbig⟩
  exact ⟨j,hj,a,hx.trans (hbig.trans (familyLiveCount_le_record S n j a ω))⟩

end ParticleReview.Shrinking
