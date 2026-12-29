module

public import ParticleTimeVolumeBlock
public import ParticleTimeVolumeScale
public import ParticleTimeFreeDelay
import all ParticleTimeMomentLower

/-! # The exceptional initial clouds for mesh moments

A failure of moment convergence can only come from a finite, row-dependent
window of late hits where every initial point has a very large strict
superlevel volume. Both cutoffs and the initial event are deterministic
functions of the model and row parameters.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {ρ p : ℝ}

/-- Logarithmic cost per tied birth under the uniform half-space bound. -/
def meshTieCost : ℝ := M.T * log 2

theorem meshTieCost_pos : 0 < meshTieCost M :=
  mul_pos (Nat.cast_pos.mpr M.T_pos) (log_pos one_lt_two)

/-- Keep only late hits in a finite deterministic window, and require
large superlevel volume for every initial label. -/
def timeVolumeWindow (δ t : ℕ → ℝ) (a K : ℝ) (n : ℕ) : Set (Noise M.toSamplerData n) :=
  timeDelayWindow M δ t a (timeMeshBound (meshTieCost M) K) n ∩
    {ω | exp (population n) < bestVolume M n ω 0}

theorem measurable_timeVolumeWindow (δ t : ℕ → ℝ) (a K : ℝ) (n : ℕ) :
    MeasurableSet (timeVolumeWindow M δ t a K n) :=
  (measurable_timeDelayWindow M δ t a _ n).inter
    (measurableSet_lt measurable_const ((measurable_bestVolume M n 0).mono
      ((completedFiltration M.toSamplerData n).le 0) le_rfl))

theorem timeVolumeWindow_prob (δ t : ℕ → ℝ) (a K : ℝ) (n : ℕ) :
    (runLaw M.toSamplerData n).real (timeVolumeWindow M δ t a K n) ≤
      (M.prior.real {x | exp (population n) ≤ timeVolume M x})^(n+2) := by
  let A := {x | timeVolume M x < exp (population n)}
  have he : {x | exp (population n) ≤ timeVolume M x} = Aᶜ := by ext; simp [A]
  rw [he,← time_seed_miss]
  refine measureReal_mono fun ω hw i => ?_
  intro hi
  exact ((show exp (population n) < bestVolume M n ω 0 from hw.2).trans_le
    (bestVolume_le M n ω 0 i)).not_ge (show timeVolume M (ω.1 i) < exp (population n) from hi).le

variable (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
  (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))

include hδ hr hρ

theorem firstHitTime_mesh_far :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ y : ℝ,
      timeMeshBound (meshTieCost M) K n ≤ y →
      (runLaw M.toSamplerData n).real {ω | y ≤ (stopIndex M.toSamplerData n ω (δ n):ℝ)}
        ≤ 1/y^3 := by
  obtain ⟨b,hb,h⟩ := firstHitTime_geometric_factorial M
  exact time_free_far M hδ hr hρ hb (fun n => h n (hδ n))

/-- On the original row, a single moderate initial volume admits an
exponential cutoff. The probability is joint, with no reweighting. -/
theorem firstHitTime_mesh_volume :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | bestVolume M n ω 0 ≤ exp (population n) ∧
        exp (a*population n) < (stopIndex M.toSamplerData n ω (δ n):ℝ)} ≤
          exp (-(exp (population n)) / (2 * population n^2)) :=
  time_volume_rows M hδ hr hρ (bestVolume M) (measurable_bestVolume M)
    (bestVolume_anti M) (bestVolume_nonneg M) (time_volume_block M)

variable {A : Type*} [MeasurableSpace A] {Q : Measure A} [IsProbabilityMeasure Q]
  {Y : A → ℝ} (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
  (hp : 0 < p) (hp' : p ≤ 1/2) (hpeak : p ≤ peakExponent M)
  (hw : TendstoInDistribution (fun n ω => (population n)^p *
    (t n - firstHitTime M (δ n) n ω)) atTop Y (runLaw M.toSamplerData) Q)

omit hr hρ ht hp hpeak hw in
theorem time_volume_second_bound (a K : ℝ) (n : ℕ) (E : Set (Noise M.toSamplerData n))
    (hm : MeasurableSet E)
    (hs : E ⊆ timeDelayWindow M δ t a (timeMeshBound (meshTieCost M) K) n)
    (hp' : p ≤ 1/2) :
    (∫ ω, (E.indicator (fun w => (population n)^p *
      (t n - firstHitTime M (δ n) n w)) ω)^2 ∂runLaw M.toSamplerData n) ≤
        timeMeshBound (meshTieCost M) K n ^ 2 * (runLaw M.toSamplerData n).real E := by
  have hi : MemLp (firstHitTime M (δ n) n) 2 (runLaw M.toSamplerData n) := by
    simpa using firstHitTime_memLp M (hδ n) n 2
  have hi' := ((((memLp_const (t n)).sub hi).const_mul ((population n)^p)).indicator
    hm.nullMeasurableSet).integrable_sq
  let B := timeMeshBound (meshTieCost M) K n
  refine (integral_mono hi' ((integrable_const (B^2)).indicator hm) ?_).trans_eq ?_
  · intro ω
    by_cases h : ω ∈ E
    · simp only [indicator_of_mem h]
      apply sq_le_sq.mpr
      change |(population n)^p * (t n - firstHitTime M (δ n) n ω)| ≤ |B|
      have hn : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [abs_mul,abs_of_nonneg (rpow_nonneg (zero_le_one.trans hn) p)]
      have hroot : (population n)^p ≤ sqrt (population n) := by
        rw [sqrt_eq_rpow]
        exact rpow_le_rpow_of_exponent_le hn hp'
      exact (mul_le_mul_of_nonneg_right hroot (abs_nonneg _)).trans
        ((hs h).2.2.trans (le_abs_self _))
    simp only [indicator_of_notMem h,zero_pow (by decide : 2 ≠ 0),le_refl]
  · rw [integral_indicator_const _ hm,smul_eq_mul,mul_comm]

include ht hp hp' hpeak hw

omit hr in
/-- Restrict the window to a measurable event when long runs outside
that event have sufficiently small probability. -/
theorem mesh_time_restrict_window (a K : ℝ) (hK : 0 < K)
    (hfar : ∀ᶠ n in atTop, ∀ y : ℝ, timeMeshBound (meshTieCost M) K n ≤ y →
      (runLaw M.toSamplerData n).real {ω | y ≤ (stopIndex M.toSamplerData n ω (δ n):ℝ)}
        ≤ 1/y^3)
    (S : ∀ n, Set (Noise M.toSamplerData n)) (hS : ∀ n, MeasurableSet (S n))
    (hsmall : ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real
      {ω | ω ∉ S n ∧ exp (a*population n) < (stopIndex M.toSamplerData n ω (δ n):ℝ)} ≤
      population n * exp (-(exp (population n)) / (2 * population n^2))) :
    TimeMoments (runLaw M.toSamplerData) (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) Q Y ↔
    Tendsto (fun n => ∫ ω, (((timeDelayWindow M δ t a (timeMeshBound (meshTieCost M) K) n
      ∩ S n).indicator (fun w => (population n)^p * (t n - firstHitTime M (δ n) n w))) ω)^2
        ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  rw [time_moments_iff_window M hδ (mesh_tolerance_zero hρ) ht hp hp' hpeak hfar hw a]
  let B := timeMeshBound (meshTieCost M) K
  let W := timeDelayWindow M δ t a B
  let E := fun n => W n ∩ S n
  let X := fun n ω => (population n)^p * (t n - firstHitTime M (δ n) n ω)
  let P := runLaw M.toSamplerData
  let J (n : ℕ) (S : Set (Noise M.toSamplerData n)) := ∫ ω, (S.indicator (X n) ω)^2 ∂P n
  have hm n : MeasurableSet (W n) := measurable_timeDelayWindow M δ t a B n
  have he n : MeasurableSet (E n) := (hm n).inter (hS n)
  have hsplit (n : ℕ) : J n (W n) = J n (E n) + J n (W n \ E n) := by
    have hi : MemLp (firstHitTime M (δ n) n) 2 (P n) := by
      simpa using firstHitTime_memLp M (hδ n) n 2
    have hi' : MemLp (X n) 2 (P n) := ((memLp_const (t n)).sub hi).const_mul _
    unfold J
    rw [← integral_add (hi'.indicator (he n).nullMeasurableSet).integrable_sq
      (hi'.indicator ((hm n).diff (he n)).nullMeasurableSet).integrable_sq]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases h : ω ∈ E n
    · have hw' : ω ∈ W n := h.1
      simp [h,hw']
    by_cases hw' : ω ∈ W n <;> simp [h,hw']
  have hcost : Tendsto (fun n => J n (W n \ E n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (time_free_decay _ K (meshTieCost_pos M).le hK.le)
      (Eventually.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _)) ?_
    filter_upwards [hsmall] with n hn
    refine (time_volume_second_bound M hδ a K n _ ((hm n).diff (he n)) sdiff_subset hp').trans
      (mul_le_mul_of_nonneg_left ((measureReal_mono ?_).trans hn) (sq_nonneg _))
    · intro ω h
      refine ⟨fun hg => h.2 ⟨h.1,hg⟩,lt_of_lt_of_le h.1.2.1 ?_⟩
      have htime : t n + 2 < firstHitTime M (δ n) n ω := h.1.1
      have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hroot : sqrt (population n) ≤ population n :=
        sqrt_le_iff.mpr ⟨zero_le_one.trans hN,le_self_pow₀ hN (by decide)⟩
      rw [abs_of_nonpos (by linarith : t n - firstHitTime M (δ n) n ω ≤ 0)]
      refine (mul_le_mul hroot (by linarith [(ht n).1] :
        -(t n - firstHitTime M (δ n) n ω) ≤ firstHitTime M (δ n) n ω)
        (by linarith) (by linarith)).trans_eq ?_
      exact mul_div_cancel₀ _ (by linarith : population n ≠ 0)
  constructor
  · intro h
    have h' := h.sub hcost
    rw [sub_zero] at h'
    exact h'.congr (fun n => sub_eq_of_eq_add (hsplit n))
  · intro h
    have h' := h.add hcost
    rw [add_zero] at h'
    exact h'.congr (fun n => (hsplit n).symm)

/-- Under the original model hypotheses this is an exact test. Its
right side involves only very late hits with every initial volume large. -/
theorem mesh_time_volume_criterion :
    ∃ a K : ℝ, 0 < a ∧ 0 < K ∧
    (TimeMoments (runLaw M.toSamplerData) (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) Q Y ↔
    Tendsto (fun n => ∫ ω, ((timeVolumeWindow M δ t a K n).indicator (fun w =>
      (population n)^p * (t n - firstHitTime M (δ n) n w)) ω)^2 ∂runLaw M.toSamplerData n)
        atTop (𝓝 0)) := by
  obtain ⟨a,ha,hsmall⟩ := firstHitTime_mesh_volume M hδ hr hρ
  obtain ⟨K,hK,hfar⟩ := firstHitTime_mesh_far M hδ hr hρ
  refine ⟨a,K,ha,hK,?_⟩
  refine mesh_time_restrict_window M hδ hρ ht hp hp' hpeak hw a K hK hfar
    (fun n => {ω | exp (population n) < bestVolume M n ω 0}) (fun n =>
      measurableSet_lt measurable_const ((measurable_bestVolume M n 0).mono
        ((completedFiltration M.toSamplerData n).le 0) le_rfl)) ?_
  filter_upwards [hsmall] with n hn
  refine (measureReal_mono ?_).trans (hn.trans (le_mul_of_one_le_left (exp_pos _).le
    (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])))
  exact fun _ h => ⟨le_of_not_gt h.1,h.2⟩

end ParticleReview.Shrinking
