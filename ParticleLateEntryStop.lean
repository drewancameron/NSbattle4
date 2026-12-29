module

public import ParticleLateEntry
public import ParticleLateStopClock
public import ParticleLatePeak
public import ParticleShrinkingLaw

/-! # A polynomially small target missed through the strict stop

The time law confines the run to order N log N births in probability.
The first-visit bound therefore applies to every cut of mass N^(-c)
for fixed c > 1. No rare-region assumption is made on the tolerance
exponent beyond positivity. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {c C : ℝ}

private theorem log_population_atTop : Tendsto (fun n => log (population n)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop)

private theorem peak_visit_vanish (hc : 1 < c) (hC : 0 < C) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ∃ j ≤ completed n ((C+1)*log (population n)), ∃ i,
        M.mass (live M.toSamplerData n ω j i) < r (c * log (population n))}) atTop (𝓝 0) := by
  obtain ⟨D,hD,hd⟩ := gaussian_peak_visit_bound M
  have ht := (peak_mass_small hc).const_mul (1 + (C+1)*D)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ ht
  filter_upwards [log_population_atTop.eventually (eventually_ge_atTop 1)] with n hn
  have hp : 0 < population n := by unfold population; positivity
  have hlog := zero_le_one.trans hn
  have hb : 1 ≤ c * log (population n) := one_le_mul_of_one_le_of_one_le hc.le hn
  apply (hd _ hb n _).trans
  rw [← mul_assoc (1 + (C+1)*D)]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have he : (completed n ((C+1) * log (population n)) : ℝ) ≤
      population n * ((C+1)*log (population n)) := Nat.floor_le (by positivity)
  linarith only [mul_le_mul_of_nonneg_right he hD,le_mul_of_one_le_right hp.le hn]

theorem gaussian_peak_missed (hc : 1 < c) (hC : 0 < C) :
    let δ := fun n => r (C * log (population n))
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ∃ j ≤ stopIndex M.toSamplerData n ω (δ n), ∃ i,
        M.mass (live M.toSamplerData n ω j i) < r (c * log (population n))}) atTop (𝓝 0) := by
  intro δ
  have hp (n) : 0 < δ n := exp_pos _
  have hd : Tendsto δ atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (log_population_atTop.const_mul_atTop hC)
  choose t ht he _ using fun n => exists_unique_evidenceCrossing M (hp n)
  have hg (n) := (likelihood_gap_eq M _ _).mpr (he n)
  have hx := centre_log M hp hd ht hg
  have hu := crossing_lln (.gaussian M) (RefreshSchedule.gaussian_reversible M) hp hd ht hg
    zero_lt_one
  simp only [RefreshSchedule.gaussian_stopIndex] at hu
  have hs := hu.add (peak_visit_vanish M hc hC)
  rw [add_zero] at hs
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hs
  filter_upwards [hx.eventually_lt_const (lt_add_one _),
    log_population_atTop.eventually (eventually_ge_atTop (-log M.evidence + 2))] with n hn hl
  simp only [δ,r,log_exp] at hn
  refine (measureReal_mono ?_).trans (measureReal_union_le ..)
  rintro ω ⟨j,hj,i,hi⟩
  by_cases hw : 1 ≤ |firstHitTime M (δ n) n ω - t n|
  · exact Or.inl (Or.inl hw)
  right
  refine ⟨j,hj.trans (Nat.le_floor ?_),i,hi⟩
  rw [← div_le_iff₀' (show 0 < population n by unfold population; positivity)]
  change firstHitTime M (δ n) n ω ≤ _
  linarith only [hn,hl,(abs_lt.mp (lt_of_not_ge hw)).2]

end ParticleReview.Shrinking
