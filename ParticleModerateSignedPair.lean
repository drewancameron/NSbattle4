module

public import ParticleLatePosteriorGram
import all ParticleLatePosteriorGram
import all ParticleG3Stopped

/-! # Fitted cross covariance at two diverging prefixes

Changing only the second prefix costs the empirical score difference for
the second mark times the empirical norm for the first. This comparison
allows the two marks to use different row-dependent observation times. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling NestedSampling.EvidenceBounds
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {f g : Point d → ℝ}
  {J K : EventRule M}

private theorem score_at (n : ℕ) (a : Label n) (hf : Measurable f) (hm : Measurable (J n)) :
    Measurable (fun ω => totalScore S n (J n ω) a ω f) := by
  apply measurable_natural_selection (fun j ω => totalScore S n j a ω f) _ hm
  intro j
  exact (measurable_totalScore S n j a hf).mono ((completedFiltration M.toSamplerData n).le _) le_rfl

theorem measurable_lateCov_pair (S : RefreshSchedule M) (hf : Measurable f)
    (hg : Measurable g) (n : ℕ) (hj : Measurable (J n)) (hk : Measurable (K n)) :
    Measurable (fun ω => lateCov S f g n ω (J n ω) (K n ω)) := by
  unfold lateCov
  exact (Finset.measurable_fun_sum _ fun a _ =>
    (score_at n a hf hj).mul (score_at n a hg hk)).div_const _

theorem lateCov_pair_gap (S : RefreshSchedule M) (f g : Point d → ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) (j k : ℕ) :
    (lateCov S f g n ω j k - lateCov S f g n ω j j)^2 ≤
      lateCov S f f n ω j j * scoreGap S g n ω k j := by
  unfold lateCov scoreGap
  rw [← sub_div,div_pow,div_mul_div_comm,← sq (population n),← Finset.sum_sub_distrib]
  simp_rw [← mul_sub,← sq]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq ..) (sq_nonneg _)

private theorem scoreGap_consistent (S : RefreshSchedule M) (hg : BB g)
    (hj : ∀ n, Measurable (J n)) (hk : ∀ n, Measurable (K n))
    (hJ : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ J n ω)
    (hK : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ K n ω) :
    PosteriorConsistent M (fun n ω => scoreGap S g n ω (K n ω) (J n ω)) 0 := by
  constructor
  · intro n
    unfold scoreGap
    exact (Finset.measurable_fun_sum _ fun a _ =>
      ((score_at n a hg.meas (hk n)).sub (score_at n a hg.meas (hj n))).pow_const 2).div_const _
  intro ε hε
  have hl := ENNReal.tendsto_ofReal (scoreGap_moving S hg.bound.choose_spec hK hJ hε)
  rw [ENNReal.ofReal_zero] at hl
  apply hl.congr
  intro n
  have hn (ω) : 0 ≤ scoreGap S g n ω (K n ω) (J n ω) := by
    unfold scoreGap population
    positivity
  simp only [sub_zero,abs_of_nonneg (hn _)]
  exact ofReal_measureReal

variable (M)

theorem gaussian_late_cov_pair_consistent (hf : BB f) (hg : BB g)
    (hj : ∀ n, Measurable (J n)) (hk : ∀ n, Measurable (K n))
    (hJ : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ J n ω)
    (hK : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ K n ω) :
    let Q := lateMarkVariance (.gaussian M)
    PosteriorConsistent M (fun n ω => lateCov (.gaussian M) f g n ω (J n ω) (K n ω))
      ((Q (fun x => f x + g x) - Q f - Q g) / 2) := by
  intro Q
  let S := RefreshSchedule.gaussian M
  have hU {u : Point d → ℝ} (hu : BB u) :
      PosteriorConsistent M (fun n ω => lateCov S u u n ω (J n ω) (J n ω)) (Q u) := by
    obtain ⟨v,hw⟩ := (gaussian_uniformLate M hu.meas hu.bound.choose_spec).marked
      (RefreshSchedule.gaussian_reversible M) hu.meas hu.bound.choose_spec hj hJ
    rw [show Q u = v from hw.limit.limUnder_eq]
    exact ⟨fun n => measurable_g3TotalCov_at_index S hu.meas hu.meas n (hj n),hw.fit⟩
  let A := fun n ω => lateCov S f g n ω (J n ω) (J n ω)
  let B := fun n ω => lateCov S f g n ω (J n ω) (K n ω)
  have hA : PosteriorConsistent M A ((Q (fun x => f x + g x) - Q f - Q g) / 2) := by
    simp only [A,S,lateCov_polarize M (f := f) (g := g),div_eq_mul_inv]
    exact (((hU (hf.add hg)).sub (hU hf)).sub (hU hg)).mul (PosteriorConsistent.const M _)
  have hD : PosteriorConsistent M (fun n ω => B n ω - A n ω) 0 := by
    refine ⟨fun n => (measurable_lateCov_pair S hf.meas hg.meas n (hj n) (hk n)).sub
      (hA.meas n),?_⟩
    intro ε hε
    have hu := ((hU hf).mul (scoreGap_consistent S hg hj hk hJ hK)).tends _ (sq_pos_of_pos hε)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => bot_le)
    intro n
    apply measure_mono
    intro ω hω
    simp only [Set.mem_ofPred_eq,mul_zero,sub_zero] at hω ⊢
    have hs := pow_le_pow_left₀ hε.le hω 2
    rw [sq_abs] at hs
    exact (hs.trans (lateCov_pair_gap S f g n ω _ _)).trans (le_abs_self _)
  simpa only [sub_add_cancel,zero_add] using hD.add hA

end ParticleReview.Shrinking
