module

public import ParticleModerateModeMissSurvival
public import ParticleLateRareIff
import all ParticleLateRareIff
import RefreshGaussianRows
import ParticlePayoffScalar
import StoppedPathDelta

/-! # Necessary mass for discovering a moving Borel subset at the strict stop

Assume the sets eventually lie in the strict rank cut of mass exp(-1).
If population times prior mass times log inverse tolerance stays bounded
along a subsequence, the probability of missing the set through the
stop is bounded away from zero on that subsequence. The deterministic
window used in the proof contains the stop with probability tending to one. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {A : ℕ → Set (Point d)} {δ : ℕ → ℝ}

theorem gaussian_mode_miss_lower (hA : ∀ n, MeasurableSet (A n))
    (hs : ∀ᶠ n in atTop, ∀ x ∈ A n, M.mass x < r 1)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop,
      population n * M.prior.real (A n) * log (1 / δ n) ≤ B →
      ε ≤ (runLaw M.toSamplerData n).real {ω |
        ∀ l ≤ stopIndex M.toSamplerData n ω (δ n), ∀ i, live M.toSamplerData n ω l i ∉ A n} := by
  obtain ⟨C,hC,h⟩ := gaussian_mode_survival M
  choose t hpos he _ using fun n => exists_unique_evidenceCrossing M (hδ n)
  have hg (n) := (likelihood_gap_eq M _ _).mpr (he n)
  have hu := crossing_lln (.gaussian M) (RefreshSchedule.gaussian_reversible M) hδ hd hpos hg
    zero_lt_one
  simp only [RefreshSchedule.gaussian_stopIndex] at hu
  have hc := centre_log M hδ hd hpos hg
  have hlog : Tendsto (fun n => log (1 / δ n)) atTop atTop :=
    tendsto_atTop.2 fun b => by
      filter_upwards [hd.eventually_lt_const (exp_pos (-b))] with n hn
      rw [one_div,log_inv]
      have hx := log_le_log (hδ n) hn.le
      rw [log_exp] at hx
      linarith only [hx]
  let D := max B 1
  let ε := exp (-2*((1+2*C)*D)) / 2
  have hε : 0 < ε := half_pos (exp_pos _)
  refine ⟨ε,hε,?_⟩
  filter_upwards [bounded_visit_scale hC D,hlog.eventually (eventually_ge_atTop 1),
    hc.eventually_lt_const (lt_add_one _),hlog.eventually (eventually_ge_atTop (-log M.evidence+2)),
    hu.eventually_lt_const hε,hs] with n hn hl ht hv hu₀ hs' hbad
  let L := log (1 / δ n)
  let k := completed n (2*L)
  obtain ⟨h1,h2,hk⟩ : M.prior.real (A n) ≤ 1/2 ∧ C * M.prior.real (A n) ≤ 1/2 ∧
      (population n + C * k) * M.prior.real (A n) ≤ (1+2*C)*D := by
    rcases (show 0 ≤ M.prior.real (A n) from measureReal_nonneg).eq_or_lt with hz|ha
    · have hD : 0 < D := zero_lt_one.trans_le (le_max_right ..)
      rw [← hz,mul_zero,mul_zero]
      exact ⟨by norm_num,by norm_num,by positivity⟩
    exact (hn ha hl (hbad.trans (le_max_left ..))).2
  have hw := h n k (hA n) hs' h1 h2
  apply le_of_not_gt
  intro hm
  have hm' := add_lt_add hm hu₀
  rw [show ε + ε = exp (-2*((1+2*C)*D)) from add_halves _] at hm'
  apply hm'.not_ge
  refine le_trans (exp_le_exp.mpr ?_) (hw.trans ((measureReal_mono ?_).trans
    (measureReal_union_le ..)))
  · unfold k L
    linarith only [hk]
  intro ω hω
  apply or_iff_not_imp_right.mpr
  intro hnot
  have hx : |firstHitTime M (δ n) n ω - t n| < 1 :=
    lt_of_not_ge fun hi => hnot (Or.inl hi)
  have hu' : stopIndex M.toSamplerData n ω (δ n) ≤ k := by
    apply Nat.le_floor
    rw [← div_le_iff₀' (show 0 < population n by unfold population; positivity)]
    change firstHitTime M (δ n) n ω ≤ 2 * log (1 / δ n)
    rw [one_div,log_inv] at hv ⊢
    linarith only [hv,ht,(abs_lt.mp hx).2]
  exact fun l hl => hω l (hl.trans hu')

theorem gaussian_mode_necessary (hA : ∀ n, MeasurableSet (A n))
    (hs : ∀ᶠ n in atTop, ∀ x ∈ A n, M.mass x < r 1)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hmiss : Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ∀ l ≤ stopIndex M.toSamplerData n ω (δ n), ∀ i, live M.toSamplerData n ω l i ∉ A n})
      atTop (𝓝 0)) :
    Tendsto (fun n => population n * M.prior.real (A n) * log (1 / δ n)) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  obtain ⟨ε,hε,h⟩ := gaussian_mode_miss_lower M hA hs hδ hd B
  filter_upwards [h,hmiss.eventually_lt_const hε] with n hn hm
  exact le_of_not_gt fun hb => hm.not_ge (hn hb.le)

end ParticleReview.Shrinking
