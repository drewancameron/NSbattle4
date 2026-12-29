module

public import ParticleShrinkingFamilyClock
public import ParticleShrinkingFamilyMoment
public import ParticleShrinkingFamilyNumeric
public import ParticleShrinkingFamilyTail

/-! # Initial families before a shrinking-tolerance stop

Family identity is inherited from the chosen survivor on every move.
A single event controls every initial label and every completed index up
to and including the first strict stop. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {ε b c : ℝ}

/-- An explicit bound at any event count. Time enters through k/(N-1).
The records include every descendant, even one already deleted. -/
theorem family_exponential_bound (n k : ℕ) {q : ℕ} (hq : 0 < q) :
    (runLaw M.toSamplerData n).real {ω | ∃ j ≤ k, ∃ a,
      2 * q * Real.exp ((k:ℝ) / (n+1:ℝ)) ≤ familyRecordCount S n j a ω} ≤
      population n / 2^q := by
  let y := Real.exp ((k:ℝ) / (n+1:ℝ))
  have hy : 0 < y := Real.exp_pos _
  have hx : 0 < 2 * q * y := by positivity
  apply (family_tail_of_moment S n k q hx (fun a => family_moment S n k a q)).trans
  have he : Real.exp ((k:ℝ) * q / (n+1:ℝ)) = y^q := by
    rw [mul_comm (k:ℝ), mul_div_assoc, Real.exp_nat_mul]
  have hf : (q.factorial : ℝ) ≤ (q:ℝ)^q := by exact_mod_cast q.factorial_le_pow
  have hN : 0 < population n := by unfold population; positivity
  rw [he, div_le_div_iff₀ (pow_pos hx _) (by positivity), mul_pow, mul_pow]
  calc
    _ ≤ population n * ((q:ℝ)^q * y^q) * 2^q := by gcongr
    _ = _ := by ring

/-- Before c log N, c < 1, no initial family is likely to accumulate a
fixed fraction of N births, even counting all accepted moves. -/
theorem family_log_bound (hc : 0 ≤ c) (hc1 : c < 1) (he : 0 < ε) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | ∃ j ≤ completed n (c * Real.log (population n)),
        ∃ a, ε * population n ≤ familyRecordCount S n j a ω} ≤
      C / Real.sqrt (population n)^p := by
  obtain ⟨q,_,C,hC,hq⟩ := family_numeric hc hc1 he p
  refine ⟨C,hC,hq.mono fun n hn => le_trans ?_ hn⟩
  have hN : 0 < population n := by unfold population; positivity
  exact family_tail_of_moment S n _ q (mul_pos he hN) (fun a => family_moment S n _ a q)

variable {δ : ℕ → ℝ}

/-- Through the first strict likelihood stop for a tolerance at least
N to the power -b eventually, for any b < 1. -/
theorem stopped_family_bound (hrev : S.Reversible) (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0)) (hb : b < 1)
    (hl : ∀ᶠ n in atTop, -Real.log (δ n) ≤ b * Real.log (population n))
    (he : 0 < ε) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | ∃ j ≤ S.stopIndex n ω (δ n),
        ∃ a, ε * population n ≤ familyLiveCount S n j a ω} ≤
      C / Real.sqrt (population n)^p := by
  obtain ⟨c,hlc,hc⟩ := exists_between (max_lt (show (0:ℝ) < 1 from one_pos) hb)
  obtain ⟨C,hC,hclock⟩ := stop_log_bound S hrev hδ hd ((le_max_right _ _).trans_lt hlc) hl p hp
  obtain ⟨D,hD,hfam⟩ := family_log_bound S ((le_max_left _ _).trans hlc.le) hc he p
  refine ⟨C + D,add_nonneg hC hD,?_⟩
  filter_upwards [hclock,hfam] with n hn hf
  rw [add_div]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add hn hf))
  rintro ω ⟨j,hj,a,ha⟩
  by_cases hs : completed n (c * Real.log (population n)) < S.stopIndex n ω (δ n)
  · exact Or.inl hs
  · exact Or.inr ⟨j,hj.trans (le_of_not_gt hs),a,ha.trans (familyLiveCount_le_record S n j a ω)⟩

theorem stopped_family_limit (hrev : S.Reversible) (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0)) (hb : b < 1)
    (hl : ∀ᶠ n in atTop, -Real.log (δ n) ≤ b * Real.log (population n)) (he : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ∃ j ≤ S.stopIndex n ω (δ n),
      ∃ a, ε * population n ≤ familyLiveCount S n j a ω}) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := stopped_family_bound S hrev hδ hd hb hl he 1 (by decide)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  simp only [pow_one] at h
  exact squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) h
    ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop C)

end ParticleReview.Shrinking
