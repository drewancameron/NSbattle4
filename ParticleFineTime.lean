module

public import ParticleFineFluid
public import ParticleOccupancyStopTimeLaw
import StoppingPath

/-! # Time at the strict hit from the fine-scale joint law

The live and remainder terms are evaluated on the same stream. The
exact clock identity retains the deterministic fluid correction until
the last step. Either scaling is allowed when its coefficient on the
other term has a finite limit. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

private theorem row_constant {u : ℕ → ℝ} {a : ℝ} (h : Tendsto u atTop (𝓝 a))
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n { _ω | ε ≤ |u n - a| }) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Metric.tendsto_nhds.mp h ε he] with n hn
  rw [Real.dist_eq] at hn
  simp [hn.not_ge]

private theorem fine_project {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν]
    {X : ∀ n, Noise M.toSamplerData n → ℝ × ℝ}
    (hX : TendstoInDistribution X atTop id (runLaw M.toSamplerData) ν)
    {u v : ℕ → ℝ} {a : ℝ} (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 0))
    (g : (ℝ × ℝ) × ℝ → ℝ) (hg : Continuous g) :
    TendstoInDistribution (fun n ω => g (X n ω,u n) + v n) atTop
      (fun z => g (z,a)) (runLaw M.toSamplerData) ν := by
  have h := continuous_comp_slutsky_rows (Y := fun n _ => u n) hg hX
    (fun _ => measurable_const) (row_constant M hu)
  simpa only [id_eq,add_zero] using continuous_comp_slutsky_rows
    (Y := fun n _ => v n) (g := fun p : ℝ × ℝ => p.1 + p.2)
    (by fun_prop) h (fun _ => measurable_const) (row_constant M hv)

private theorem fine_clock (hδ : ∀ n, 0 < δ n)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (n : ℕ) (ω : Noise M.toSamplerData n) :
    t n - firstHitTime M (δ n) n ω = -log (stopMean M δ n ω) +
      (log (normalizedRemainder M δ n ω) - log M.evidence) +
      log (fluidLiveMean M (t n) M.likelihood) := by
  have hm : 0 < fluidLiveMean M (t n) M.likelihood :=
    div_pos (remainderCentre_pos M (ht n).1.le) (Real.exp_pos _)
  have hlog : log (normalizedRemainder M δ n ω) - log M.evidence =
      t n - firstHitTime M (δ n) n ω + log (stopMean M δ n ω / fluidLiveMean M (t n) M.likelihood) :=
    log_weight_time M hδ ht n ω (stopMean_pos M δ n ω)
  rw [hlog,log_div (stopMean_pos M δ n ω).ne' hm.ne']
  ring

/-- On the root-population scale the live deficit contributes with
coefficient j, possibly zero. -/
theorem fine_time (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (hjoint : TendstoInDistribution (fun n ω =>
      ((population n * occupancyScale n (δ n))^peakExponent M * (-log (stopMean M δ n ω)),
        sqrt (population n) * M.evidence * (log (normalizedRemainder M δ n ω) - log M.evidence)))
      atTop id (runLaw M.toSamplerData) ν)
    {j : ℝ} (hj : Tendsto (occupancyTimeRatio M δ) atTop (𝓝 j)) :
    TendstoInDistribution (fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      atTop (fun z => j*z.1 + z.2 / M.evidence) (runLaw M.toSamplerData) ν := by
  have hv := hj.mul (fine_fluid M hδ hr ht)
  rw [mul_zero] at hv
  have h := fine_project M hjoint hj hv (fun p => p.2*p.1.1 + p.1.2 / M.evidence) (by fun_prop)
  refine h.congr ?_ Filter.EventuallyEq.rfl
  intro n
  apply ae_of_all
  intro ω
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hp := Real.rpow_pos_of_pos (occupancyNorm_pos n (δ n)) (peakExponent M)
  dsimp only [occupancyTimeRatio]
  rw [fine_clock M hδ ht n ω]
  field_simp

/-- On the inverse peak-deficit scale the remainder contributes with
coefficient j divided by evidence. -/
theorem fine_time_inverse (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (hjoint : TendstoInDistribution (fun n ω =>
      ((population n * occupancyScale n (δ n))^peakExponent M * (-log (stopMean M δ n ω)),
        sqrt (population n) * M.evidence * (log (normalizedRemainder M δ n ω) - log M.evidence)))
      atTop id (runLaw M.toSamplerData) ν)
    {j : ℝ} (hj : Tendsto (fun n => (occupancyTimeRatio M δ n)⁻¹) atTop (𝓝 j)) :
    TendstoInDistribution (fun n ω => (population n * occupancyScale n (δ n))^peakExponent M *
      (t n - firstHitTime M (δ n) n ω)) atTop
      (fun z => z.1 + j*z.2 / M.evidence) (runLaw M.toSamplerData) ν := by
  have h := fine_project M hjoint hj (fine_fluid M hδ hr ht)
    (fun p => p.1.1 + p.2*p.1.2 / M.evidence) (by fun_prop)
  refine h.congr ?_ Filter.EventuallyEq.rfl
  intro n
  apply ae_of_all
  intro ω
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hp : 0 < sqrt (population n) := by unfold population; positivity
  dsimp only [occupancyTimeRatio]
  rw [fine_clock M hδ ht n ω,inv_div]
  field_simp

end ParticleReview.Shrinking
