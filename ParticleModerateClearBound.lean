module

public import ParticleModerateClearMinor
public import ParticleLateEdgeVisitGrowth
import RefreshGaussianRows
import RefreshDomination

/-! # Expected number of events spent in a fixed cut interval

The live count in a strict inner cut is monotone on every stream.
When the maximum mass is in the half-open interval from that cut
up to a fixed outer mass below one, the deleted label is outside,
and the replacement enters with a uniformly positive probability.
Sum this drift over all events. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling ParticleReview.Shrinking
namespace ParticleReview.Moderate
variable {d : ℕ} {M : Model d} {a u b : ℝ}

private theorem clearance_step
    (hc : ∀ {q : ℝ}, a ≤ q → q < u → ∀ x, M.mass x ≤ q →
      b ≤ replacementTest M q (rankMark M a) x)
    (n j : ℕ) :
    let S := RefreshSchedule.gaussian M
    let μ := runLaw M.toSamplerData n
    let L (k : ℕ) := ∫ ω, S.liveMean n ω k (rankMark M a) ∂μ
    b * μ.real {ω | S.currentMass n ω j ∈ Ico a u} ≤
      population n * (L (j+1) - L j) := by
  intro S μ L
  let D := M.toSamplerData
  let A := {ω | S.currentMass n ω j ∈ Ico a u}
  let g := rankMark M a
  have hg := rankMark_measurable M a
  have bg := rankMark_bound M a
  have hA : MeasurableSet[deletionSigma D n j] A := by
    have hm : Measurable[deletionSigma D n j] (fun ω => S.currentMass n ω j) := by
      simp_rw [← S.mass_deleted_succ]
      exact M.measurable_mass.comp (S.measurable_deleted_deletionHistory n j)
    exact hm measurableSet_Ico
  have hG := (deletionSigma_le_completed_succ D n j).trans ((completedFiltration D n).le _)
  have hi := (S.borelBirthLaw n j _ hg ⟨1,bg⟩).2.1
  have hbirth : b * μ.real A ≤ ∫ ω in A, g (S.birth n ω (j+1)) ∂μ := by
    rw [← setIntegral_condExp hG hi hA,mul_comm,← smul_eq_mul,← setIntegral_const]
    apply integral_mono_ae (integrable_const _) integrable_condExp.integrableOn
    filter_upwards [ae_restrict_of_ae (S.condExp_birth n j _ hg ⟨1,bg⟩),
      ae_restrict_mem (hG _ hA)] with ω hω hw
    rw [hω]
    have hp (i) : b ≤ refreshProduct M S.moves (M.mass (S.deleted n ω (j+1)))
        g (S.live n ω j i) := by
      rw [S.mass_deleted_succ,show S.moves = _ from RefreshSchedule.gaussian_moves M,
        refreshProduct_gaussian_eq_replacementTest M _ _ hg bg]
      exact hc hw.1 hw.2 _ (S.mass_live_le_currentMass n ω j i)
    apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
    refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ)
      fun (i : Fin (n+1)) _ => hp ((victimLabel S n j ω).succAbove i))
    simp [mul_comm]
  let V (k : ℕ) ω := S.liveMean n ω k g
  have hv (k : ℕ) : Integrable (V k) μ :=
    Integrable.of_bound (measurable_scheduled_liveMean S hg n k).aestronglyMeasurable
      1 (ae_of_all _ fun ω => abs_liveMean S bg n ω k)
  let Δ ω := population n * (V (j+1) ω - V j ω)
  have hΔ : Integrable Δ μ := ((hv (j+1)).sub (hv j)).const_mul _
  have hn : 0 ≤ᵐ[μ] Δ := ae_of_all _ fun ω =>
    mul_nonneg (by unfold population; positivity) (sub_nonneg.mpr
      (rank_live_monotone S a n ω (Nat.le_succ j)))
  have he : EqOn (fun ω => g (S.birth n ω (j+1))) Δ A := by
    intro ω hω
    have hd : g (S.deleted n ω (j+1)) = 0 := by
      apply ite_eq_right
      rw [S.mass_deleted_succ]
      exact hω.1.not_gt
    unfold Δ V
    rw [S.population_mul_liveMean_succ_sub,hd,sub_zero]
  rw [setIntegral_congr_fun (hG _ hA) he] at hbirth
  refine hbirth.trans ((setIntegral_le_integral hΔ hn).trans_eq ?_)
  unfold Δ
  rw [integral_const_mul,integral_sub (hv _) (hv _)]

/-- Uniform in the population and the inner cut, with constant depending
only on the Gaussian model and the outer cut. -/
theorem gaussian_clearance_bound (M : Model d) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {a : ℝ}, 0 < a → ∀ n k : ℕ,
      c * a * ∑ j ∈ Finset.range k, (runLaw M.toSamplerData n).real
        {ω | currentMass M n ω j ∈ Ico a u} ≤ population n := by
  obtain ⟨c,hc,h⟩ := gaussian_rank_minor_at M hu
  refine ⟨c,hc,?_⟩
  intro a ha n k
  let S := RefreshSchedule.gaussian M
  let μ := runLaw M.toSamplerData n
  let L (i : ℕ) := ∫ ω, S.liveMean n ω i (rankMark M a) ∂μ
  have hL : L k ≤ 1 := by
    have hi : Integrable (fun ω => S.liveMean n ω k (rankMark M a)) μ :=
      Integrable.of_bound (measurable_scheduled_liveMean S
        (rankMark_measurable M a) n k).aestronglyMeasurable 1
        (ae_of_all _ fun ω => abs_liveMean S (rankMark_bound M a) n ω k)
    exact (integral_mono hi (integrable_const (1:ℝ)) fun ω =>
      (le_abs_self _).trans (abs_liveMean S (rankMark_bound M a) n ω k)).trans_eq (by simp)
  have hL0 : 0 ≤ L 0 := integral_nonneg fun ω => rank_live_nonneg S a n ω 0
  rw [Finset.mul_sum]
  simp_rw [← RefreshSchedule.gaussian_currentMass]
  refine (Finset.sum_le_sum (fun j _ =>
    clearance_step (M := M) (u := u) (a := a) (b := c*a)
      (fun {q} hq hq' => h ha hq hq') n j)).trans ?_
  change ∑ j ∈ Finset.range k, population n * (L (j+1) - L j) ≤ _
  rw [← Finset.mul_sum,Finset.sum_range_sub]
  exact mul_le_of_le_one_right (by unfold population; positivity)
    ((sub_le_self _ hL0).trans hL)

end ParticleReview.Moderate
