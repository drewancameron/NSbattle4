module

public import ParticleWideGain

/-! # Transfer of the drift gain to two fixed polygon evaluations

The mean increment between the completed prefixes loses at most hb/32
at each endpoint when interpolated. The two G2T.61 displacement bounds
are uniform in the deterministic unit-bounded test on each row. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling EvidenceBounds
open scoped Topology
namespace ParticleReview.Growing.Wide
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem fixed_gain (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) (hrev : S.Reversible)
    {h b : ℝ} (hh : h ∈ Ioc (0:ℝ) 1) (hb : 0 < b) :
    ∀ᶠ n in atTop, ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      (∀ j, completed (K n) (h/2) ≤ j → j < completed (K n) h →
        b ≤ ∫ ω, predictiveDrift S (K n) ω j f ∂runLaw M (K n)) →
      h/16*b ≤ (∫ ω, polygon S (K n) ω h f ∂runLaw M (K n)) -
        (∫ ω, polygon S (K n) ω (h/2) f ∂runLaw M (K n)) := by
  obtain ⟨L,_,hgap⟩ := record_sub_polygon_bound S K hp hrev hh.1.le
  obtain ⟨_,_,hP⟩ := polygon_moment S K hp hrev hh.1.le
  have hz : Tendsto (fun n => Real.sqrt (fraction (K n)) * (2*1) +
      fraction (K n) * (L*1)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,zero_mul,add_zero] using (hp.sqrt.mul_const (2*1 : ℝ)).add (hp.mul_const (L*1))
  have hh0 := hh.1
  filter_upwards [mean_gain S K hp hrev hh hb,
    hz.eventually_le_const (by positivity : 0 < h/32*b)] with n hg hn f hf bf hd
  have he (t : ℝ) (ht : t ∈ Icc 0 h) :
      |(∫ ω, centeredRecord S (K n) ω (completed (K n) t) f ∂runLaw M (K n)) -
       (∫ ω, polygon S (K n) ω t f ∂runLaw M (K n))| ≤ h/32*b := by
    obtain ⟨hm,hl⟩ := hgap n t ht hf bf
    have hi := (hP n t ht hf bf).1.integrable (by norm_num)
    rw [← integral_sub (integrable_centered S (K n) _ (show BB f from ⟨hf,1,bf⟩)) hi]
    simpa only [Measure.restrict_univ] using
      (abs_setIntegral_le_two hm univ).trans (hl.trans hn)
  linarith only [hg hf bf hd, (abs_le.mp (he h ⟨hh0.le,le_rfl⟩)).2,
    (abs_le.mp (he (h/2) ⟨(half_pos hh0).le,half_le_self hh0.le⟩)).1]

end ParticleReview.Growing.Wide
