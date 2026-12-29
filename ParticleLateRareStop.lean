module

public import ParticleLateRareCount
public import ParticleShrinkingGaussian
import RefreshGaussianRows

/-! # Small-cut occupancy through the first strict Gaussian hit

The target fraction may itself tend to zero. The bound includes all
historical visits as well as the largest live count up to the hit.
Only the stopping-clock error uses an asymptotic bound. The row
estimate at the deterministic comparison time holds for every n. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ a ε : ℕ → ℝ}

/-- Normalized historical count, including every live label and every
deletion through the observation index. -/
def rareVisits (n : ℕ) (a ε δ : ℝ) : Set (Noise M.toSamplerData n) :=
  {ω | ∃ l ≤ stopIndex M.toSamplerData n ω δ,
    ε ≤ recordMean M n ω l (rankMark M a)}

private theorem rare_mass_bound (n : ℕ) {ε δ : ℝ} (he : 0 < ε) (hd : δ ∈ Ioc (0:ℝ) 1) :
    let H := 1 + |log M.evidence| - log δ
    let K := completed n H
    1 + max 0 ((K:ℝ) / population n - log (population n*ε)) ≤
      (2 + |log M.evidence|) * (1 + max 0 (log (1 / (population n * δ * ε)))) := by
  intro H K
  have hN : 0 < population n := by unfold population; positivity
  have hδ := hd.1
  have hH : 0 ≤ H := sub_nonneg.mpr ((log_nonpos hδ.le hd.2).trans (by positivity))
  have hk : (K:ℝ) / population n ≤ H := (div_le_iff₀' hN).mpr
    (Nat.floor_le (mul_nonneg hN.le hH))
  let L := max 0 (log (1 / (population n * δ * ε)))
  have hL : 0 ≤ L := le_max_left ..
  have hb : -log δ - log (population n*ε) ≤ L := by
    refine le_trans ?_ (le_max_right _ _)
    rw [one_div,log_inv,log_mul (by positivity : population n*δ ≠ 0) he.ne',
      log_mul hN.ne' hδ.ne',log_mul hN.ne' he.ne']
    exact le_of_eq (by ring)
  change _ ≤ (2 + |log M.evidence|)*(1+L)
  have hg : max 0 ((K:ℝ) / population n - log (population n*ε)) ≤
      1 + |log M.evidence| + L := by
    unfold H at hk
    exact max_le (by positivity) (by linarith only [hk,hb])
  linarith only [hg,hL,mul_nonneg (abs_nonneg (log M.evidence)) hL]

theorem gaussian_rare_stopped_bound :
    ∃ D η : ℝ, 0 ≤ D ∧ 0 < η ∧ ∀ p : ℕ, 0 < p → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ {a ε δ : ℝ}, a ∈ Icc (0:ℝ) (r 1) → ε ∈ Ioc (0:ℝ) 1 → δ ∈ Ioo (0:ℝ) η →
      (runLaw M.toSamplerData n).real (rareVisits M n a ε δ) ≤
        C / Real.sqrt (population n)^p +
          D * (population n * a * (1 + max 0 (log (1 / (population n * δ * ε))))) := by
  let S := RefreshSchedule.gaussian M
  obtain ⟨B,hB,hb⟩ := gaussian_rare_records M
  obtain ⟨η,hη,h⟩ := uniform_bound S (RefreshSchedule.gaussian_reversible M) one_pos
  refine ⟨B*(2+|log M.evidence|),min η 1,by positivity,by positivity,?_⟩
  intro p hp
  obtain ⟨C,hC,hc⟩ := h p hp
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with n hn
  intro a ε δ ha he hd
  let H := 1 + |log M.evidence| - log δ
  let K := completed n H
  have hd' := lt_min_iff.mp hd.2
  have hN : 0 < population n := by unfold population; positivity
  have ha0 := ha.1
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hn (hb n K ha he)).trans (add_le_add_right ?_ _)))
  · rintro ω ⟨l,hl,hω⟩
    by_cases hw : l ≤ K
    · refine Or.inr ⟨l,hw,?_⟩
      rwa [RefreshSchedule.gaussian_recordMean]
    left
    refine ⟨δ,hd.1,hd'.1,Or.inr (Or.inl ?_)⟩
    have hh : H < (stopIndex M.toSamplerData n ω δ:ℝ)/population n := by
      apply lt_of_not_ge
      intro hh
      exact hw (hl.trans (Nat.le_floor ((div_le_iff₀' hN).mp hh)))
    rw [show S.stopIndex n ω δ = _ from RefreshSchedule.gaussian_stopIndex M n ω δ]
    refine le_trans ?_ (le_abs_self _)
    unfold H at hh
    linarith only [hh,neg_le_abs (log M.evidence)]
  · have hu := rare_mass_bound M n he.1 (show δ ∈ Ioc (0:ℝ) 1 from ⟨hd.1,hd'.2.le⟩)
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu (mul_nonneg hN.le ha0)) hB).trans_eq (by ring)

theorem gaussian_rare_stopped (ha : ∀ n, 0 ≤ a n) (he : ∀ n, ε n ∈ Ioc (0:ℝ) 1)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : Tendsto (fun n => population n * a n *
      (1 + max 0 (log (1 / (population n * δ n * ε n))))) atTop (𝓝 0)) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real
      (rareVisits M n (a n) (ε n) (δ n))) atTop (𝓝 0) := by
  obtain ⟨D,η,_,hη,h⟩ := gaussian_rare_stopped_bound M
  obtain ⟨C,_,hc⟩ := h 1 one_pos
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hu := ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop C).add (ht.const_mul D)
  simp only [mul_zero,zero_add] at hu
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ hu
  filter_upwards [hc,hd.eventually_lt_const hη,
    ht.eventually_lt_const (show 0 < r 1 from Real.exp_pos _)] with n hn hh hl
  have h1 : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm : a n ≤ r 1 := (le_mul_of_one_le_left (ha n) h1).trans
    ((le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans h1) (ha n))
      (le_add_of_nonneg_right (le_max_left ..))).trans hl.le)
  simpa only [pow_one,Function.comp_apply] using hn ⟨ha n,hm⟩ (he n) ⟨hδ n,hh⟩

theorem gaussian_rare_live (ha : ∀ n, 0 ≤ a n) (he : ∀ n, ε n ∈ Ioc (0:ℝ) 1)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : Tendsto (fun n => population n * a n *
      (1 + max 0 (log (1 / (population n * δ n * ε n))))) atTop (𝓝 0)) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ∃ l ≤ stopIndex M.toSamplerData n ω (δ n),
        ε n ≤ liveMean M.toSamplerData n ω l (rankMark M (a n))}) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => measureReal_nonneg) _ (gaussian_rare_stopped M ha he hδ hd ht)
  intro n
  refine measureReal_mono ?_
  rintro ω ⟨l,hl,hω⟩
  refine ⟨l,hl,hω.trans ?_⟩
  rw [← RefreshSchedule.gaussian_liveMean M,← RefreshSchedule.gaussian_recordMean M,
    RefreshSchedule.recordMean_eq_liveMean_add_deleted]
  exact le_add_of_nonneg_right (div_nonneg
    (Finset.sum_nonneg fun _ _ => rankMark_nonneg ..) (by unfold population; positivity))

/-- A single scale condition rules out every fixed positive live fraction.
For tolerances bounded below by a constant over the population, only
vanishing expected initial count is needed. -/
theorem gaussian_rare_no_fraction (ha : ∀ n, 0 ≤ a n)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : Tendsto (fun n => population n * a n *
      (1 + max 0 (log (1 / (population n * δ n))))) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ∃ l ≤ stopIndex M.toSamplerData n ω (δ n),
        c ≤ liveMean M.toSamplerData n ω l (rankMark M (a n))}) atTop (𝓝 0) := by
  let e := min c 1
  have he : 0 < e := lt_min hc one_pos
  have hu := ht.const_mul (1 + |log e|)
  rw [mul_zero] at hu
  have hm : Tendsto (fun n => population n * a n *
      (1 + max 0 (log (1 / (population n * δ n * e))))) atTop (𝓝 0) := by
    apply squeeze_zero _ _ hu
    · intro n
      have := ha n
      unfold population
      positivity
    · intro n
      have hp : 0 < population n := by unfold population; positivity
      have hd' := hδ n
      let L := max 0 (log (1 / (population n * δ n)))
      have hL : 0 ≤ L := le_max_left ..
      have hw : max 0 (log (1 / (population n * δ n * e))) ≤ L + |log e| := by
        refine max_le (by positivity) ?_
        rw [← div_div,Real.log_div (by positivity) he.ne',sub_eq_add_neg]
        exact add_le_add (le_max_right ..) (neg_le_abs _)
      change _ ≤ (1+|log e|)*(population n * a n * (1+L))
      rw [mul_left_comm (1+|log e|)]
      exact mul_le_mul_of_nonneg_left
        (by linarith only [hw,mul_nonneg (abs_nonneg (log e)) hL]) (mul_nonneg hp.le (ha n))
  apply squeeze_zero (fun _ => measureReal_nonneg) _
    (gaussian_rare_live M ha (ε := fun _ => e) (fun _ => ⟨he,min_le_right ..⟩) hδ hd hm)
  intro n
  exact measureReal_mono fun _ ⟨l,hl,hh⟩ => ⟨l,hl,(min_le_left ..).trans hh⟩

end ParticleReview.Shrinking
