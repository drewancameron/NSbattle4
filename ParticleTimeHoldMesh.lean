module

public import ParticleTimeHoldTail
public import ParticleTimeMoments

/-! # Time moments at and near a positive mesh ratio under a weak logarithmic bound

The proof uses the logarithmic bound up to an exponentially large
threshold. It can hold even when the prior has no positive moment of
the absolute log likelihood. No change is made to the physical stop.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {x : Point d} {ρ : ℝ}

/-- Every polynomial tail on the prior log likelihood gives the
weaker estimate needed at a positive mesh ratio. -/
theorem priorLogSqrtTail_of_priorLogTail (h : PriorLogTail M) : PriorLogSqrtTail M := by
  obtain ⟨a,C,ha,hC,h⟩ := h
  refine ⟨a,ha,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (log C / a)] with u hu hc
  refine (h _ (one_le_exp (sq_nonneg u))).trans ?_
  rw [← exp_mul,div_le_iff₀ (exp_pos _),← exp_add,← log_le_iff_le_exp hC]
  have hu' : 0 ≤ u := by linarith
  nlinarith only [(div_le_iff₀ ha).mp hc,
    mul_nonneg ha.le (mul_nonneg hu' (sub_nonneg.mpr hu))]

/-- For a positive tolerance the integrability part of the delay test
is automatic, on every row and for any finite deterministic scale. -/
theorem negligibleDelay_iff_integral (hδ : ∀ n, 0 < δ n) (t a : ℕ → ℝ) :
    NegligibleDelay M δ t a ↔
      Tendsto (fun n => ∫ ω, ((timeDelayEvent M δ t n).indicator (fun w =>
        a n * (t n - firstHitTime M (δ n) n w)) ω)^2 ∂runLaw M.toSamplerData n)
          atTop (𝓝 0) := by
  refine ⟨fun h => h.2,fun h => ⟨Eventually.of_forall fun n => ?_,h⟩⟩
  have hi : MemLp (firstHitTime M (δ n) n) 2 (runLaw M.toSamplerData n) := by
    simpa using firstHitTime_memLp M (hδ n) n 2
  exact (((memLp_const (t n)).sub hi).const_mul (a n)).indicator (measurable_timeDelayEvent M δ t n).nullMeasurableSet

/-- Transfer any given weak time law at a power up to the smaller of
the Gaussian and peak exponents. -/
theorem time_moments_of_log_sqrt_tail {A : Type*} [MeasurableSpace A] {Q : Measure A}
    [IsProbabilityMeasure Q] {Y : A → ℝ} {p : ℝ}
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hscale : ∀ᶠ n in atTop, log ((1+δ n)/δ n) ≤ sqrt (population n) / 2)
    (hlog : PriorLogSqrtTail M)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hpeak : p ≤ peakExponent M)
    (hw : TendstoInDistribution (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) atTop Y (runLaw M.toSamplerData) Q) :
    TimeMoments (runLaw M.toSamplerData) (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) Q Y := by
  obtain ⟨_,_,h⟩ := time_hold_tail M hδ hd ht hscale hlog (time_scale_le hp')
    (time_fluidGap_tail M hδ hd ht hp hp' hpeak)
  exact time_moments_of_tail hw h

/-- Below dimension 4b the ordinary Gaussian limit also transfers
under the same bounds, including every positive mesh ratio. -/
theorem time_gaussian_moments_of_log_sqrt_tail (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hscale : ∀ᶠ n in atTop, log ((1+δ n)/δ n) ≤ sqrt (population n) / 2)
    (hdim : (d:ℝ) < 4*M.b) (hlog : PriorLogSqrtTail M) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) id := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : 1/2 ≤ peakExponent M := (le_div_iff₀ hd').mpr (by linarith only [hdim])
  simp only [sqrt_eq_rpow]
  exact time_moments_of_log_sqrt_tail M hδ hd ht hscale hlog (by norm_num) le_rfl hp
    (by simpa only [sqrt_eq_rpow] using shrinking_time_raw M hdim hδ hd ht)

variable (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
  (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
  (hdim : 4*M.b ≤ (d:ℝ))
include hx hδ hr hρ ht hdim

/-- Only the second-moment contribution of the late event remains. -/
theorem mesh_time_moments_iff_integral :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id ↔
      Tendsto (fun n => ∫ ω, ((timeDelayEvent M δ t n).indicator (fun w =>
        (population n)^peakExponent M * (t n - firstHitTime M (δ n) n w)) ω)^2
          ∂runLaw M.toSamplerData n) atTop (𝓝 0) :=
  (mesh_time_moments_iff M hx hδ hr hρ ht hdim).trans (negligibleDelay_iff_integral M hδ _ _)

variable (hlog : PriorLogSqrtTail M)
include hlog

theorem mesh_time_moments_of_log_sqrt_tail :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id := by
  have hp : peakExponent M ≤ 1/2 := by
    have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
    exact (div_le_iff₀ hd).mpr (by linarith only [hdim])
  exact time_moments_of_log_sqrt_tail M hδ (mesh_tolerance_zero hρ) ht
    (mesh_hold_scale hδ hr hρ) hlog (peakExponent_pos M) hp le_rfl
    (mesh_time_law M hx hδ hr hρ ht hdim)

theorem mesh_time_variance_of_log_sqrt_tail :
    let V := variance id (meshEndpointLaw M x hr : Measure ℝ)
    0 < V ∧
    Tendsto (fun n => ((population n)^peakExponent M)^2 *
      variance (firstHitTime M (δ n) n) (runLaw M.toSamplerData n)) atTop (𝓝 V) :=
  ⟨meshEndpointLaw_variance_pos M x hr hdim,
    (TimeMoments.scale (X := fun n => firstHitTime M (δ n) n)
      (mesh_time_moments_of_log_sqrt_tail M hx hδ hr hρ ht hdim hlog)
      (fun _ => by unfold population; positivity)).2.2.2.2⟩

end ParticleReview.Shrinking
