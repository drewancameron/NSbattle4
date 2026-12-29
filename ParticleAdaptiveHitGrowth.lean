module

public import ParticleAdaptiveHitScale
public import ParticleScaleAttempts

/-! # Growth of the limiting scaled variances of the two capped reports

At each fixed level b take the population limit first, with cap H(b) > b.
Then take b to infinity at fixed attempt count. Equal clipping endpoints
make the fitted sampler and oracle identical on every row. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview
variable {d : ℕ} (M : Model d) {σ : ℝ} (κ : ℝ)

inductive ThresholdVariance
  | time
  | relativeSurvival

/-- The second choice divides by the square of the true survival probability. -/
def thresholdVariance (σ : ℝ) (kind : ThresholdVariance) (H b : ℝ) (n : ℕ) : ℝ :=
  let S := clippedRule M (σ^2) (σ^2) κ
  let μ := runLaw M.toSamplerData n
  match kind with
  | .time => population n * variance (S.hitTime H b n) μ
  | .relativeSurvival => population n * variance (S.survival H b n) μ / (r b)^2

theorem thresholdVariance_population (hσ : 0 < σ) (kind : ThresholdVariance)
    {b H : ℝ} (hb : b ∈ Ico 0 H) :
    Tendsto (thresholdVariance M κ σ kind H b) atTop (𝓝 (scaledGaussianVariance M σ b)) := by
  have he := (oracleXiCov_strict_unit M (σ^2) (σ^2) κ hb.1).symm.trans
    (oracleXiCov_equal_clip_strict_unit M κ hσ.le hb.1)
  rw [← he]
  let S := clippedRule M (σ^2) (σ^2) κ
  cases kind with
  | time => exact S.hitTime_variance κ (sq_pos_of_pos hσ) le_rfl (.inl rfl) hb
  | relativeSurvival => exact S.survival_relative_variance κ (sq_pos_of_pos hσ) le_rfl (.inl rfl) hb

variable (H : ℝ → ℝ) (hH : ∀ b, 0 ≤ b → b < H b)

/-- Here k is the attempt count minus one. The population index varies
only inside the limit, and the cap is fixed across those rows. -/
def thresholdRatio (σ : ℝ) (kind : ThresholdVariance) (k : ℕ) (b : ℝ) : ℝ :=
  limUnder atTop (thresholdVariance (scaleAttempts M k) κ σ kind (H b) b) / b

include hH

theorem thresholdRatio_eq (hσ : 0 < σ) (kind : ThresholdVariance) (k : ℕ) :
    thresholdRatio M κ H σ kind k =ᶠ[atTop] scaleRatio M σ k := by
  filter_upwards [eventually_ge_atTop 0] with b hb
  unfold thresholdRatio scaleRatio
  rw [(thresholdVariance_population (scaleAttempts M k) κ hσ kind
    (show b ∈ Ico 0 (H b) from ⟨hb,hH b hb⟩)).limUnder_eq]

/-- For all sufficiently large fixed attempt counts the limiting scaled
variance grows linearly in log inverse mass, with a strictly positive penalty. -/
theorem thresholdRatio_eventually (hσ : 0 < σ) :
    ∃ δ ε, ScaleBounds M σ δ ε ∧ ∀ᶠ k : ℕ in atTop, ∀ kind : ThresholdVariance,
      let R := thresholdRatio M κ H σ kind k
      1 < 1/(1-2*δ^(k+1)) ∧
      1/(1-2*δ^(k+1)) ≤ liminf R atTop ∧
      liminf R atTop ≤ limsup R atTop ∧
      limsup R atTop ≤ 1/(1-2*(1-ε)^(k+1)) := by
  obtain ⟨δ,ε,hs,he⟩ := scaledGaussian_eventually M hσ
  refine ⟨δ,ε,hs,?_⟩
  filter_upwards [he] with k hk kind R
  have h := thresholdRatio_eq M κ H hH hσ kind k
  dsimp only [R]
  rw [liminf_congr h,limsup_congr h]
  exact hk

/-- The attempt count tends to infinity last. Neither assertion needs a
limit in b at any fixed attempt count. -/
theorem thresholdRatio_ideal (hσ : 0 < σ) (kind : ThresholdVariance) :
    Tendsto (fun k => liminf (thresholdRatio M κ H σ kind k) atTop) atTop (𝓝 1) ∧
    Tendsto (fun k => limsup (thresholdRatio M κ H σ kind k) atTop) atTop (𝓝 1) := by
  have h k := (thresholdRatio_eq M κ H hH hσ kind k).symm
  obtain ⟨hl,hu⟩ := scaledGaussian_ideal M hσ
  exact ⟨hl.congr (fun k => liminf_congr (h k)),hu.congr (fun k => limsup_congr (h k))⟩

/-- In the other direction, keep T fixed and choose a sufficiently large
scale multiplier. The population limit grows at least exponentially in b. -/
theorem thresholdVariance_large :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ σ : ℝ in atTop, ∃ D : ℝ, 0 < D ∧
      ∀ᶠ b : ℝ in atTop, ∀ kind : ThresholdVariance,
        D * Real.exp (γ*b) ≤ limUnder atTop (thresholdVariance M κ σ kind (H b) b) := by
  obtain ⟨γ,hγ,he⟩ := scaledGaussian_large M
  refine ⟨γ,hγ,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with σ hs hσ
  obtain ⟨D,hD,hd⟩ := hs
  refine ⟨D,hD,?_⟩
  filter_upwards [hd,eventually_ge_atTop 0] with b hb hb0 kind
  rw [(thresholdVariance_population M κ hσ kind
    (show b ∈ Ico 0 (H b) from ⟨hb0,hH b hb0⟩)).limUnder_eq]
  exact hb

end ParticleReview
