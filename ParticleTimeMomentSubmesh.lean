module

public import ParticleTimeMomentFine
public import ParticleTimeMomentBound
public import ParticleFineLaw

/-! # Transfer on the finer scale below the population mesh

The ratio and inverse-ratio laws can both be read at scales bounded
by a constant times the smaller of √N and (NR)^p. The bound on the
log remainder is only used on the delayed runs.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t a : ℕ → ℝ} {x : Point d} {j : ℝ}
  (hδ : ∀ n, 0 < δ n) (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
  (hl : CubicTail (runLaw M.toSamplerData) (fun n ω =>
    sqrt (population n) * |log (normalizedRemainder M δ n ω) - log M.evidence|))

include hδ hr ht hl

/-- The scale may exceed either natural normalization by a bounded factor. -/
theorem time_fine_moments_of_log {A : Type*} [MeasurableSpace A] {Q : Measure A}
    [IsProbabilityMeasure Q] {Y : A → ℝ} (ha : ∀ n, 0 < a n)
    {B : ℝ} (hB : 0 < B)
    (hb : ∀ᶠ n in atTop, a n ≤ B * sqrt (population n) ∧
      a n ≤ B * (population n * occupancyScale n (δ n))^peakExponent M)
    (hw : TendstoInDistribution (fun n ω => a n * (t n - firstHitTime M (δ n) n ω))
      atTop Y (runLaw M.toSamplerData) Q) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => a n * (t n - firstHitTime M (δ n) n ω)) Q Y := by
  let L := fun n => a n / B
  have hL (n) : 0 < L n := div_pos (ha _) hB
  have hroot := hb.mono fun _ hn => (div_le_iff₀' hB).mpr hn.1
  have hpeak := hb.mono fun _ hn => (div_le_iff₀' hB).mpr hn.2
  have hg := time_fineGap_tail M hδ hr ht hL hroot hpeak
  have h := time_tail_of_log M hδ (mesh_tolerance_zero hr) ht
    (hroot.mono fun n hn => ⟨(hL n).le,hn⟩) hg hl
  have hu : CubicTail (runLaw M.toSamplerData) (fun n ω =>
      |a n * (t n - firstHitTime M (δ n) n ω)|) := by
    refine (h.const_mul hB).mono (Eventually.of_forall fun n ω => ?_)
    rw [← abs_of_pos hB,← abs_mul,← mul_assoc,show B * L n = a n from mul_div_cancel₀ _ hB.ne']
  obtain ⟨_,_,hu⟩ := hu
  exact time_moments_of_tail hw hu

theorem submesh_time_moments_of_log (hx : M.V x = 0)
    (hj : Tendsto (occupancyTimeRatio M δ) atTop (𝓝 j)) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      (fineJointLaw M x (meshPeakCoefficient M x) (peakExponent M))
      (fun z => j*z.1 + z.2 / M.evidence) := by
  have hj' := hj.eventually_le_const (show j < |j|+1 from (le_abs_self j).trans_lt (lt_add_one _))
  refine time_fine_moments_of_log M hδ hr ht hl (fun n => by unfold population; positivity)
    (show 0 < |j|+1 by positivity) ?_ (submesh_time_law M hx hδ hr ht hj)
  filter_upwards [hj'] with n hn
  exact ⟨le_mul_of_one_le_left (sqrt_nonneg _) (le_add_of_nonneg_left (abs_nonneg _)),
    (div_le_iff₀ (rpow_pos_of_pos (occupancyNorm_pos ..) _)).mp hn⟩

omit hδ hr ht hl in
private theorem time_peak_scale (hj : Tendsto (fun n => (occupancyTimeRatio M δ n)⁻¹)
    atTop (𝓝 j)) :
    ∀ᶠ n in atTop, (population n * occupancyScale n (δ n))^peakExponent M ≤
      (|j|+1) * sqrt (population n) ∧
      (population n * occupancyScale n (δ n))^peakExponent M ≤
        (|j|+1) * (population n * occupancyScale n (δ n))^peakExponent M := by
  filter_upwards [hj.eventually_le_const ((le_abs_self j).trans_lt (lt_add_one _))] with n hn
  rw [occupancyTimeRatio,inv_div] at hn
  exact ⟨(div_le_iff₀ (by unfold population; positivity : 0 < sqrt (population n))).mp hn,
    le_mul_of_one_le_left (rpow_pos_of_pos (occupancyNorm_pos ..) _).le
      (le_add_of_nonneg_left (abs_nonneg _))⟩

theorem submesh_time_inverse_moments_of_log (hx : M.V x = 0)
    (hj : Tendsto (fun n => (occupancyTimeRatio M δ n)⁻¹) atTop (𝓝 j)) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n * occupancyScale n (δ n))^peakExponent M *
        (t n - firstHitTime M (δ n) n ω))
      (fineJointLaw M x (meshPeakCoefficient M x) (peakExponent M))
      (fun z => z.1 + j*z.2 / M.evidence) :=
  time_fine_moments_of_log M hδ hr ht hl (fun _ => rpow_pos_of_pos (occupancyNorm_pos ..) _)
    (by positivity) (time_peak_scale M hj) (submesh_time_inverse_law M hx hδ hr ht hj)

theorem submesh_time_peak_moments_of_log (hx : M.V x = 0)
    (hj : Tendsto (occupancyTimeRatio M δ) atTop atTop) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n * occupancyScale n (δ n))^peakExponent M *
        (t n - firstHitTime M (δ n) n ω))
      (finePowerLaw (fineRate_pos M x) (meshPeakCoefficient M x) (peakExponent M)) id :=
  time_fine_moments_of_log M hδ hr ht hl (fun _ => rpow_pos_of_pos (occupancyNorm_pos ..) _)
    (by positivity) (time_peak_scale M hj.inv_tendsto_atTop)
    (submesh_time_peak_law M hx hδ hr ht hj)

end ParticleReview.Shrinking
