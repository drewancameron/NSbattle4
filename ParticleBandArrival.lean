module

public import ParticleBandArrivalPre
import CutoffDynamics

/-! # First arrivals and live presence at the strict stop

A visit persists whenever the terminal maximum is at least the cut
containing the target. The chance of a first visit between the early
prefix and the hit costs at most a constant times the population times
the prior volume, plus the upper time tail. This latter estimate is for
the entire stopped history and uses no terminal cutoff event. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- No label strictly under the terminal maximum can have been deleted.
The terminal maximum itself may have multiple copies. -/
theorem band_missed_of_live {n k : ℕ} {A : Set (Point d)} {a : ℝ}
    {ω : Noise M.toSamplerData n} (hs : ∀ x ∈ A, M.mass x < a)
    (hq : a ≤ currentMass M n ω k) (hm : ∀ i, live M.toSamplerData n ω k i ∉ A) :
    ω ∈ occupancyMissed M A n k := by
  induction k with
  | zero =>
    intro l hl
    exact Nat.eq_zero_of_le_zero hl ▸ hm
  | succ k ih =>
    have hprev : ∀ i, live M.toSamplerData n ω k i ∉ A := by
      intro i hi
      by_cases hv : i = victim M.toSamplerData (live M.toSamplerData n ω k) (ω.2 k).1
      · subst i
        have he : M.mass (deleted M.toSamplerData n ω (k+1)) < a := hs _ hi
        exact (hq.trans (currentMass_le_mass_deleted M n ω (Nat.lt_succ_self k))).not_gt he
      · apply hm i
        rwa [live,Function.update_of_ne hv]
    intro l hl
    rcases hl.eq_or_lt with he|he
    · subst l
      exact hm
    exact ih (hq.trans (antitone_currentMass M n ω (Nat.le_succ k))) hprev l
      (Nat.le_of_lt_succ he)

/-- A finite-row upper bound on the cost of replacing historical
avoidance through a deterministic prefix by absence at the hit. -/
theorem band_arrival_upper {n j : ℕ} {A : Set (Point d)} {a ρ : ℝ}
    (hs : ∀ x ∈ A, M.mass x < a) (hj : ∀ ω, j ≤ stopIndex M.toSamplerData n ω ρ) :
    (runLaw M.toSamplerData n).real {ω | ∀ i,
      live M.toSamplerData n ω (stopIndex M.toSamplerData n ω ρ) i ∉ A} ≤
    (runLaw M.toSamplerData n).real (occupancyMissed M A n j) +
      (runLaw M.toSamplerData n).real {ω | currentMass M n ω
        (stopIndex M.toSamplerData n ω ρ) < a} := by
  refine (measureReal_mono ?_).trans (measureReal_union_le ..)
  intro ω hm
  apply or_iff_not_imp_right.mpr
  intro hq l hl
  exact band_missed_of_live M hs (le_of_not_gt hq) hm l (hl.trans (hj ω))

/-- The loss in historical avoidance over the remaining time window.
The constant does not depend on the set, tolerance or population. -/
theorem band_arrival_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {ρ : ℝ} {A : Set (Point d)},
      1 ≤ log (1 / ρ) → MeasurableSet A → (∀ x ∈ A, M.mass x < r 1) →
      (runLaw M.toSamplerData n).real (occupancyMissed M A n (bandPre n ρ)) ≤
      (runLaw M.toSamplerData n).real {ω | ω ∈ occupancyMissed M A n
        (stopIndex M.toSamplerData n ω ρ)} +
      (runLaw M.toSamplerData n).real {ω | bandPost M n ρ < stopIndex M.toSamplerData n ω ρ} +
      C * (population n * M.prior.real A) := by
  obtain ⟨c,hc,h⟩ := occupancy_continue M
  let b := 3 + |log M.evidence|
  have hb : 1 ≤ b := by unfold b; linarith only [abs_nonneg (log M.evidence)]
  refine ⟨b*c,mul_pos (zero_lt_one.trans_le hb) hc,?_⟩
  intro n ρ A hL hA hs
  let μ := runLaw M.toSamplerData n
  let j := bandPre n ρ
  let u := bandPost M n ρ
  let E := occupancyMissed M A n j
  have hp : 0 ≤ M.prior.real A := measureReal_nonneg
  have he : μ.real E ≤ 1 := measureReal_le_one
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨hju,hlen⟩ := band_window_length M n ρ hL
  rcases le_total (c * M.prior.real A) 1 with hsmall|hbig
  · have hcont := h hju hA hs (sub_nonneg.mpr hsmall)
      (measurable_occupancyMissed M hA n j) (fun _ hw => hw)
    have hpow := one_add_mul_le_pow (show -2 ≤ -(c * M.prior.real A) by
      linarith only [hsmall]) (u-j)
    rw [← sub_eq_add_neg] at hpow
    have hmul := (mul_le_mul_of_nonneg_right hpow (measureReal_nonneg (μ := μ) (s := E))).trans
      hcont
    have hcost : ((u-j:ℕ):ℝ) * (c * M.prior.real A) * μ.real E ≤
        b*c * (population n * M.prior.real A) := by
      refine (mul_le_of_le_one_right (by positivity) he).trans ?_
      exact (mul_le_mul_of_nonneg_right hlen (mul_nonneg hc.le hp)).trans_eq
        (by unfold b; ring)
    have he' : μ.real E ≤ (1 + ((u-j:ℕ):ℝ) * -(c * M.prior.real A)) * μ.real E +
        b*c * (population n * M.prior.real A) := by linarith only [hcost]
    refine he'.trans (add_le_add (hmul.trans
      ((measureReal_mono ?_).trans (measureReal_union_le ..))) le_rfl)
    intro ω hw
    exact or_iff_not_imp_right.mpr fun hlate l hl => hw.2 l (hl.trans (le_of_not_gt hlate))
  · refine he.trans ((le_trans hbig ?_).trans
      (le_add_of_nonneg_left (add_nonneg measureReal_nonneg measureReal_nonneg)))
    exact (le_mul_of_one_le_left (mul_nonneg hc.le hp) (one_le_mul_of_one_le_of_one_le hb hN)).trans_eq
      (by ring)

variable {A : ℕ → Set (Point d)} {δ a : ℕ → ℝ} {τ η : ℝ}

/-- No additional cutoff assumption is needed for historical avoidance. -/
theorem band_arrival_lower (hA : ∀ n, MeasurableSet (A n)) (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 0))
    (hs : ∀ᶠ n in atTop, ∀ x ∈ A n, M.mass x < a n)
    (hτ : Tendsto (fun n => population n * M.prior.real (A n) * log (1 / δ n)) atTop (𝓝 τ))
    (hη : 0 < η) :
    ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real (occupancyMissed M (A n) n (bandPre n (δ n))) ≤
      (runLaw M.toSamplerData n).real {ω | ω ∈ occupancyMissed M (A n) n
        (stopIndex M.toSamplerData n ω (δ n))} + η := by
  obtain ⟨C,_,hb⟩ := band_arrival_bound M
  obtain ⟨u,D,hu,_,hpost⟩ := band_post_bound M 1 one_pos
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hL := occupancy_log hδ hd
  have hp : Tendsto (fun n => population n * M.prior.real (A n)) atTop (𝓝 0) := by
    refine (hτ.div_atTop hL).congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    exact mul_div_cancel_right₀ _ hn.ne'
  have hcost := ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop D).add (hp.const_mul C)
  rw [mul_zero,add_zero] at hcost
  filter_upwards [hs,hL.eventually_ge_atTop 1,ha.eventually_lt_const (show 0 < r 1 from exp_pos _),
    hpost,hd.eventually_lt_const hu,hcost.eventually_le_const hη] with n hs' hl ha' hu' hd' hn
  have he := hu' (hδ n) hd'
  rw [pow_one] at he
  refine (hb hl (hA n) (fun _ hx => (hs' _ hx).trans ha')).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl ((add_le_add he le_rfl).trans hn)

/-- At finite entrance intensity, the stopped absence probability
differs from prefix survival by at most the terminal exit probability
and an arbitrarily small error, even if exit is not rare. -/
theorem band_arrival (hA : ∀ n, MeasurableSet (A n)) (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 0))
    (hs : ∀ᶠ n in atTop, ∀ x ∈ A n, M.mass x < a n)
    (hτ : Tendsto (fun n => population n * M.prior.real (A n) * log (1 / δ n)) atTop (𝓝 τ))
    (hη : 0 < η) :
    ∀ᶠ n in atTop, |(runLaw M.toSamplerData n).real {ω | ∀ i,
        live M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n)) i ∉ A n} -
      (runLaw M.toSamplerData n).real (occupancyMissed M (A n) n (bandPre n (δ n)))| ≤
      (runLaw M.toSamplerData n).real {ω | currentMass M n ω
        (stopIndex M.toSamplerData n ω (δ n)) < a n} + η := by
  filter_upwards [hs,band_pre_le_stop M hδ hd,band_arrival_lower M hA hδ hd ha hs hτ hη]
    with n hs' hj hl
  have hu := band_arrival_upper M hs' hj
  rw [abs_le]
  refine ⟨neg_le_sub_iff_le_add.mpr ?_,
    (sub_le_iff_le_add'.mpr hu).trans (le_add_of_nonneg_right hη.le)⟩
  refine hl.trans (add_le_add (measureReal_mono ?_) (le_add_of_nonneg_left measureReal_nonneg))
  exact fun _ hw => hw _ le_rfl

end ParticleReview.Shrinking
