module

public import ParticleLatePosteriorMean
public import ParticleLateMatrix

/-! # Mean convergence of stopped G3 covariance entries

A mixed entry is bounded in absolute value by one of the two fitted
diagonals. For a fixed positive tolerance, the two slots refer to the
first strict hit. For diverging observation times, polarization at one
common prefix identifies the same covariance as the joint total CLT.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling NestedSampling.EvidenceBounds
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {f g : Point d → ℝ}
  {B V t δ : ℝ} {J K : EventRule M} {Y : ∀ n, Noise M.toSamplerData n → ℝ}

private theorem cross_le (S : RefreshSchedule M) (f g : Point d → ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (j k : ℕ) :
    2 * |lateCov S f g n ω j k| ≤ lateCov S f f n ω j j + lateCov S g g n ω k k := by
  have hN : 0 < population n := by unfold population; positivity
  unfold lateCov
  rw [abs_div,abs_of_pos hN,← mul_div_assoc,← add_div,← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ hN.le
  apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) zero_le_two).trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [abs_mul]
  nlinarith only [sq_nonneg (|totalScore S n j a ω f| - |totalScore S n k a ω g|),
    sq_abs (totalScore S n j a ω f),sq_abs (totalScore S n k a ω g)]

theorem g3_cross_mean (hf : BB f) (hg : BB g)
    (h : PosteriorConsistent M (fun n ω => lateCov S f g n ω (J n ω) (K n ω)) V) :
    G3MeanConsistency M (fun n ω => lateCov S f g n ω (J n ω) (K n ω)) V := by
  refine g3_variance_mean S (B := max hf.bound.choose hg.bound.choose) h ?_
  intro n ω
  have hu := cross_le S f g n ω (J n ω) (K n ω)
  rcases le_total (lateCov S f f n ω (J n ω) (J n ω))
      (lateCov S g g n ω (K n ω) (K n ω)) with he | he
  · exact ⟨g,K n ω,fun x => (hg.bound.choose_spec x).trans (le_max_right ..),by linarith⟩
  · exact ⟨f,J n ω,fun x => (hf.bound.choose_spec x).trans (le_max_left ..),by linarith⟩

theorem LateMarkLimits.fit_mean (h : LateMarkLimits S f Y J V) (hf : BB f)
    (hm : ∀ n, Measurable (J n)) :
    G3MeanConsistency M (fun n ω => lateCov S f f n ω (J n ω) (J n ω)) V :=
  g3_cross_mean hf hf ⟨fun n => measurable_g3TotalCov_at_index S hf.meas hf.meas n (hm n),h.fit⟩

variable (M)

theorem g3StoppedCov_mean (hδ : 0 < δ) (ht : 0 < t)
    (heq : remainderCentre M t = δ * deadCentre M t) (hf : BB f) (hg : BB g) :
    G3MeanConsistency M (g3StoppedCov M δ f g) (markedLimitCov M t f t g) :=
  g3_cross_mean (S := .gaussian M) (J := fun n ω => stopIndex M.toSamplerData n ω δ)
    (K := fun n ω => stopIndex M.toSamplerData n ω δ) hf hg
    ⟨measurable_g3StoppedCov M δ hf.meas hg.meas,g3StoppedCov_consistent M hδ ht heq hf hg⟩

private theorem lateCov_polarize (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    let A := fun h => lateCov (.gaussian M) h h n ω k k
    lateCov (.gaussian M) f g n ω k k = (A (fun x => f x + g x) - A f - A g) * (2:ℝ)⁻¹ := by
  have he (i) : totalScore (.gaussian M) n k i ω (fun x => f x + g x) =
      totalScore (.gaussian M) n k i ω f + totalScore (.gaussian M) n k i ω g := by
    simpa only [one_mul] using totalScore_linear_pair (.gaussian M) n k i ω f g 1 1
  simp only [lateCov,he,← sub_div,div_mul_eq_mul_div,Finset.sum_mul,← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem gaussian_late_cov_mean (hf : BB f) (hg : BB g) (hm : ∀ n, Measurable (J n))
    (hl : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ J n ω) :
    let Q := lateMarkVariance (.gaussian M)
    G3MeanConsistency M (fun n ω => lateCov (.gaussian M) f g n ω (J n ω) (J n ω))
      ((Q (fun x => f x + g x) - Q f - Q g) / 2) := by
  intro Q
  have hU {p : Point d → ℝ} (hp : BB p) :
      PosteriorConsistent M (fun n ω => lateCov (.gaussian M) p p n ω (J n ω) (J n ω)) (Q p) := by
    obtain ⟨v,hw⟩ := (gaussian_uniformLate M hp.meas hp.bound.choose_spec).marked
      (RefreshSchedule.gaussian_reversible M) hp.meas hp.bound.choose_spec hm hl
    rw [show Q p = v from hw.limit.limUnder_eq]
    exact ⟨fun n => measurable_g3TotalCov_at_index (.gaussian M) hp.meas hp.meas n (hm n),hw.fit⟩
  apply g3_cross_mean hf hg
  simp only [lateCov_polarize M (f := f) (g := g),div_eq_mul_inv]
  exact (((hU (hf.add hg)).sub (hU hf)).sub (hU hg)).mul (PosteriorConsistent.const M _)

end ParticleReview.Shrinking
