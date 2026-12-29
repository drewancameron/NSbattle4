module

public import ParticleOccupancyWindow
public import ParticleLateRareIff
import all ParticleLateRareIff

/-! # Avoiding a small moving set through a deterministic window

The window runs from initialization through `completed n (2 * log (1 / δ n))`
births. Absence refers to the whole history, as in `gaussian_mode_survival`.
One eventual index serves every measurable set in the strict cut of
mass exp(-1) whose scaled prior mass is at most the budget `B`. The
constant `H` depends only on the model. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} {δ : ℕ → ℝ}

private theorem occupancy_exp_le {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    exp (-(2*x)) ≤ 1-x := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith only [hu]))
  nlinarith only [mul_nonneg hx (sub_nonneg.mpr hu)]

/-- A per-birth avoidance factor `1 - C p` survives the whole window
when population times `p` times log inverse tolerance stays bounded. -/
theorem occupancy_survival_factor (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    {C : ℝ} (hC : 0 < C) (B : ℝ) :
    ∀ᶠ n in atTop, ∀ {p : ℝ}, 0 ≤ p → population n * p * log (1 / δ n) ≤ B →
      1/2 ≤ 1 - C*p ∧
      exp (-(4*C*B)) ≤ (1 - C*p)^(completed n (2 * log (1 / δ n))) := by
  have hlog := occupancy_log hδ hd
  have hp : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hw := (hp.const_div_atTop B).const_mul C
  rw [mul_zero] at hw
  filter_upwards [hlog.eventually (eventually_ge_atTop 1),
    hw.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with n hl hx
  intro p hp₀ hb
  have hN : 0 < population n := by unfold population; positivity
  have hL : 0 < log (1 / δ n) := zero_lt_one.trans_le hl
  have h₀ : population n * p ≤ B :=
    (le_mul_of_one_le_right (mul_nonneg hN.le hp₀) hl).trans hb
  have hpb : p ≤ B / population n := (le_div_iff₀' hN).mpr h₀
  have hcp : C*p ≤ 1/2 := (mul_le_mul_of_nonneg_left hpb hC.le).trans hx.le
  have hc₀ : 0 ≤ C*p := mul_nonneg hC.le hp₀
  refine ⟨by linarith only [hcp],?_⟩
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le (occupancy_exp_le hc₀ hcp) _)
  rw [← exp_nat_mul]
  apply exp_le_exp.mpr
  have hk : (completed n (2 * log (1 / δ n)):ℝ) ≤ population n * (2 * log (1 / δ n)) :=
    Nat.floor_le (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right hk (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hc₀),
    mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 4*C)]

variable (M : Model d)

/-- Initialization and every birth through the window avoid a set of
bounded scaled prior mass with probability at least `exp (-(H * B))`. -/
theorem occupancy_avoid (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    ∃ H : ℝ, 0 < H ∧ ∀ B : ℝ, 0 ≤ B → ∀ᶠ n in atTop, ∀ {A : Set (Point d)},
      MeasurableSet A → (∀ x ∈ A, M.mass x < r 1) →
      population n * M.prior.real A * log (1 / δ n) ≤ B →
      exp (-(H*B)) ≤ (runLaw M.toSamplerData n).real {ω |
        ∀ l ≤ completed n (2 * log (1 / δ n)), ∀ i, live M.toSamplerData n ω l i ∉ A} := by
  obtain ⟨C,hC,h⟩ := gaussian_mode_survival M
  refine ⟨2*(1+2*C),by positivity,?_⟩
  intro B hB
  have hlog := occupancy_log hδ hd
  filter_upwards [bounded_visit_scale hC B,hlog.eventually (eventually_ge_atTop 1)] with n hn hl
  intro A hA hs hb
  obtain ⟨h1,h2,hk⟩ : M.prior.real A ≤ 1/2 ∧ C * M.prior.real A ≤ 1/2 ∧
      (population n + C * completed n (2 * log (1 / δ n))) * M.prior.real A ≤ (1+2*C)*B := by
    rcases (show 0 ≤ M.prior.real A from measureReal_nonneg).eq_or_lt with hz|ha
    · rw [← hz,mul_zero,mul_zero]
      exact ⟨by norm_num,by norm_num,by positivity⟩
    exact (hn ha hl hb).2
  refine le_trans (exp_le_exp.mpr ?_) (h n _ hA hs h1 h2)
  linarith only [hk]

end ParticleReview.Shrinking
