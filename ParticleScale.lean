module

public import ParticleScaleBand
public import ParticleScaleGrowth
public import ParticleScaleLower
public import ParticleScaleMinorization
public import ParticleScaleRejection
public import ParticleScaleSchedule
public import ParticleScaleEnergy
public import ParticleScaleAccepted

/-! # Logarithmic variance growth at the matching Gaussian scale

These statements concern the deterministic backward covariance. The
replacement at time s takes T attempts of covariance σ² exp(-2s/d) I.
Only the terminal log mass varies inside each limit. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview
variable {d : ℕ} (M : Model d) {σ δ ε s b : ℝ}

def scaledGaussianVariance (σ b : ℝ) := scaleClockVariance (scaleSchedule M σ) b

theorem scaledGaussian_lower (hs : 0 ≤ s) (hsb : s ≤ b) (hδ : 0 ≤ δ)
    (hr : ∀ x, M.mass x < r s →
      δ ≤ 1 - ∫ z, massAcceptance M (r s) x (x+z) ∂scaleNormal d σ s) :
    δ^M.T * scaleVar (scaleSchedule M σ) b s ≤ scalePair (scaleSchedule M σ) b s := by
  have hK : (scaleKernel M σ s).IsReversible M.prior :=
    scaleSchedule_reversible M σ s ⟨0,M.T_pos⟩
  exact scalePair_lower _ (scaleSchedule_measurable M σ) (scaleSchedule_reversible M σ)
    hs hsb _ hK (scaleSchedule_moves M σ s) hδ
    (scaleStep_lower M σ s hr (scaleAccepted_nonneg M σ s))

theorem scaledGaussian_upper (hs : 0 ≤ s) (hsb : s ≤ b) (he : ε < 1)
    (h : ScaleMinorizes M s (scaleKernel M σ s) ε) :
    |scalePair (scaleSchedule M σ) b s| ≤ (1-ε)^M.T * scaleVar (scaleSchedule M σ) b s := by
  apply scalePair_bound _ (scaleSchedule_measurable M σ) (scaleSchedule_reversible M σ) hs hsb he
  rw [scaleSchedule_moves]
  intro R hR
  rw [(List.mem_replicate.mp hR).2]
  exact h

/-- Both one-step bounds use the same constants for every attempt count. -/
def ScaleBounds (σ δ ε : ℝ) : Prop :=
  δ ∈ Ioo (0:ℝ) 1 ∧ ε ∈ Ioo (0:ℝ) 1 ∧ δ ≤ 1-ε ∧
  ∀ᶠ s : ℝ in atTop, ScaleMinorizes M s (scaleKernel M σ s) ε ∧
    ∀ x, M.mass x < r s →
      δ ≤ 1 - ∫ z, massAcceptance M (r s) x (x+z) ∂scaleNormal d σ s

theorem scaleBounds_exists (hσ : 0 < σ) : ∃ δ ε, ScaleBounds M σ δ ε := by
  obtain ⟨δ,hδ,hd⟩ := scaleRejects M hσ
  obtain ⟨ε,he,hu⟩ := scaleMinorizes M hσ
  refine ⟨min δ (1-ε),ε,⟨lt_min hδ.1 (sub_pos.mpr he.2),
    lt_of_le_of_lt (min_le_left _ _) hδ.2⟩,he,min_le_right _ _,?_⟩
  filter_upwards [hd,hu] with s hs h
  exact ⟨h,fun x hx => (min_le_left _ _).trans (hs x hx)⟩

/-- A finite-attempt penalty and explicit asymptotic bounds for every
fixed attempt count in the sufficient mixing regime. -/
theorem scaledGaussian_growth (h : ScaleBounds M σ δ ε) (hmix : (1-ε)^M.T < 1/2) :
    1 < 1/(1-2*δ^M.T) ∧
    1/(1-2*δ^M.T) ≤ liminf (fun b => scaledGaussianVariance M σ b / b) atTop ∧
    liminf (fun b => scaledGaussianVariance M σ b / b) atTop ≤
      limsup (fun b => scaledGaussianVariance M σ b / b) atTop ∧
    limsup (fun b => scaledGaussianVariance M σ b / b) atTop ≤ 1/(1-2*(1-ε)^M.T) := by
  obtain ⟨hd,hε,hle,he⟩ := h
  obtain ⟨t,ht⟩ := eventually_atTop.1 (he.and (eventually_ge_atTop (0:ℝ)))
  apply scaleGrowth (ht t le_rfl).2 (pow_pos hd.1 M.T) (pow_le_pow_left₀ hd.1.le hle M.T) hmix
  intro b hb
  refine ⟨_,_,scaleClock_equation _ (scaleSchedule_measurable M σ)
    (scaleSchedule_reversible M σ) ((ht t le_rfl).2.trans hb),rfl,?_⟩
  intro s hs
  obtain ⟨⟨hu,hl⟩,hs₀⟩ := ht s hs.1
  exact ⟨scaledGaussian_lower M hs₀ hs.2 hd.1.le hl,
    le_trans (le_abs_self _) (scaledGaussian_upper M hs₀ hs.2 hε.2 hu)⟩

/-- With any fixed number of attempts, sufficiently large constant
multipliers force at least exponential growth in the terminal log mass. -/
theorem scaledGaussian_large :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ σ : ℝ in atTop, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ b : ℝ in atTop, C * Real.exp (γ*b) ≤ scaledGaussianVariance M σ b := by
  have hp : Continuous (fun δ : ℝ => δ^M.T) := by fun_prop
  have he : ∀ᶠ δ : ℝ in 𝓝[<] (1:ℝ), 1/2 < δ^M.T :=
    (hp.continuousWithinAt (x := 1) (s := Iio 1)).eventually
      (lt_mem_nhds (show 1/2 < (1:ℝ)^M.T by simp; norm_num))
  have hm : ∀ᶠ δ : ℝ in 𝓝[<] 1, δ ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨δ,hδ,hpow⟩ := (hm.and he).exists
  refine ⟨2*δ^M.T-1,by linarith,?_⟩
  filter_upwards [scaleRejects_large M hδ] with σ h
  obtain ⟨t,ht⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop (0:ℝ)))
  apply scaleExponentialGrowth (ht t le_rfl).2 hpow
  intro b hb
  exact ⟨_,_,scaleClock_equation _ (scaleSchedule_measurable M σ)
    (scaleSchedule_reversible M σ) ((ht t le_rfl).2.trans hb),rfl,fun s hs =>
      scaledGaussian_lower M (ht s hs.1).2 hs.2 hδ.1.le (ht s hs.1).1⟩

end ParticleReview
