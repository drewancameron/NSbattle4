module

public import ParticleBandBase
public import ParticleModeratePeak

/-! # Uniform error bounds for marks near the crossing rank

Above the population mesh, the inverse square root of the population
is eventually at most the square root of the crossing rank. The resulting
bound holds over every completed event. The same constant works for
each deterministic unit mark, including marks changing with the row. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

/-- For every unit mark supported strictly below twice the crossing
rank, the supremum of the absolute error is tight on the band scale. -/
theorem band_total_mark (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ {f : Point d → ℝ}, Measurable f →
      (∀ x, |f x| ≤ 1) → (∀ x, 2 * r (t n) ≤ M.mass x → f x = 0) →
      (runLaw M.toSamplerData n).real {ω | ∃ k : ℕ, B * bandWidth n (t n) ≤
        |gridTotal (.gaussian M) f n ω k - ∫ x, f x ∂M.prior|} ≤ η := by
  obtain ⟨B,b,hB,hb,h⟩ := gaussian_small_cut_endpoint M η hη
  have hr := band_rank_zero M hδ hd ht
  have hg := tendsto_sqrt_atTop.comp (band_rank_large M hδ hd hbig ht)
  refine ⟨B * (sqrt 2 + 1),by positivity,?_⟩
  filter_upwards [h,hr.eventually_le_const (half_pos hb),hg.eventually_ge_atTop 1] with n hn hs hu
  intro f hf bf hf'
  have hp : 0 < population n := by unfold population; positivity
  have ht' : 0 < r (t n) := exp_pos _
  have h1 : 1 / sqrt (population n) ≤ sqrt (r (t n)) := by
    simp only [Function.comp_apply,sqrt_mul hp.le] at hu
    exact (div_le_iff₀' (sqrt_pos.mpr hp)).mpr hu
  have h2 : 2 * r (t n) ∈ Ioc (0:ℝ) b := ⟨by positivity,by linarith only [hs]⟩
  refine (measureReal_mono ?_).trans (hn _ h2 hf bf hf')
  rintro ω ⟨k,hk⟩
  refine ⟨k,le_trans ?_ (mul_le_mul_of_nonneg_left hk (sqrt_nonneg _))⟩
  rw [sqrt_mul two_pos.le]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) hB.le).trans_eq ?_
  rw [bandWidth,sqrt_div ht'.le,mul_left_comm (sqrt (population n)),mul_div_cancel₀ _
    (sqrt_pos.mpr hp).ne']
  ring

/-- The strict rank indicator is centered at exactly its prior mass.
The threshold can be arbitrarily small relative to the crossing rank. -/
theorem band_total (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ a ∈ Ioc (0:ℝ) (2 * r (t n)),
      (runLaw M.toSamplerData n).real {ω | ∃ k : ℕ, B * bandWidth n (t n) ≤
        |gridTotal (.gaussian M) (rankMark M a) n ω k - a|} ≤ η := by
  obtain ⟨B,hB,h⟩ := band_total_mark M hδ hd hbig ht hη
  refine ⟨B,hB,?_⟩
  filter_upwards [h,(band_rank_zero M hδ hd ht).eventually_le_const (half_pos one_pos)]
    with n hn hr
  intro a ha
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha.1.le,ha.2.trans (by linarith only [hr])⟩
  have hu := hn (rankMark_measurable M a) (rankMark_bound M a)
    (fun x hx => ite_eq_right (ha.2.trans hx).not_gt)
  rwa [integral_rankMark M ha'] at hu

end ParticleReview.Shrinking
