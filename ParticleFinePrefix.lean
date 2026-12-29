module

public import ParticleOccupancyReciprocalCount
public import ParticleOccupancyScale
public import ParticleOccupancyCuts
import ParticleLateRareSurvival
import ParticleHitBound
import RefreshGaussianRows

/-! # Fixed prefixes on the finer scale below the population mesh

Assume `N δ_N → 0`, so the occupancy scale `R_N` diverges. For fixed `a > 0`
and a fixed number `J` of sweeps, no live label lies strictly inside rank
`a / (N R_N)` after `completed n J` events, with probability tending to one.
The proof uses the whole-history survival bound `gaussian_visit_survival`,
whose exponent is at most `2 (1 + C J) a / R_N`.

For every fixed `b > 0` some integer horizon beyond any prescribed `J₀` puts
the post-replacement maximum rank at or below `b` with probability tending to
one. This is the fixed-horizon bound `hit_failure_bound` on the Gaussian row. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Shrinking

variable {d : ℕ}

/-- Below the population mesh, the strict cut of rank `a / (N R_N)` is empty
after any fixed number of sweeps, with probability tending to one. -/
theorem fine_prefix_zero (M : Model d) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0)) {a : ℝ} (ha : 0 < a) (J : ℕ) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      0 < strictCount M (a / (population n * occupancyScale n (δ n))) n ω (completed n J)})
      atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := gaussian_visit_survival M
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n => a / population n) atTop (𝓝 0) := hN.const_div_atTop a
  have hCsmall : Tendsto (fun n => C * (a / population n)) atTop (𝓝 0) := by
    simpa using hsmall.const_mul C
  have hr1 : (0:ℝ) < r 1 := exp_pos _
  have hlim : Tendsto (fun n => 2 * (1 + C * J) * a / occupancyScale n (δ n)) atTop (𝓝 0) :=
    (occupancyScale_tendsto hδ hr).const_div_atTop _
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hlim
  filter_upwards [hsmall.eventually_le_const hr1,
    hsmall.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    hCsmall.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with n h1 h2 h3
  have hNpos : 0 < population n := by unfold population; positivity
  have hRpos := occupancyScale_pos n (δ n)
  have hs := occupancyNorm_pos n (δ n)
  set c := a / (population n * occupancyScale n (δ n)) with hcdef
  have hc : 0 < c := div_pos ha hs
  have hcN : c ≤ a / population n :=
    div_le_div_of_nonneg_left ha.le hNpos (population_le_occupancyNorm n (δ n))
  set k := completed n (J:ℝ) with hkdef
  have hk : (k:ℝ) ≤ population n * J := Nat.floor_le (by positivity)
  have hsurv := h n k hc (hcN.trans h1) (hcN.trans h2)
    ((mul_le_mul_of_nonneg_left hcN hC.le).trans h3)
  let μ := runLaw M.toSamplerData n
  let A : Set (Noise M.toSamplerData n) := {ω | 0 < strictCount M c n ω k}
  let S : Set (Noise M.toSamplerData n) :=
    {ω | ∀ l ≤ k, ∀ i, c ≤ M.mass (live M.toSamplerData n ω l i)}
  have hG := (deletionSigma_le_completed_succ M.toSamplerData n k).trans
    ((completedFiltration M.toSamplerData n).le _)
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const ((measurable_strictCount_deletion M c n k).mono hG le_rfl)
  have hSA : S ⊆ Aᶜ := by
    intro ω hω hpos
    have hz : strictCount M c n ω k = 0 := by
      unfold strictCount
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : rankMark M c (live M.toSamplerData n ω k i) = 0 :=
        ite_eq_right (hω k le_rfl i).not_gt
      exact hi
    change 0 < strictCount M c n ω k at hpos
    rw [hz] at hpos
    exact lt_irrefl _ hpos
  have hle : μ.real S ≤ 1 - μ.real A := by
    rw [← probReal_compl_eq_one_sub (μ := μ) hA]
    exact measureReal_mono hSA
  change μ.real A ≤ _
  have hexp : 1 - 2 * (population n + C * k) * c ≤ μ.real S := by
    refine le_trans ?_ hsurv
    have := Real.add_one_le_exp (-2 * (population n + C * k) * c)
    linarith only [this]
  have hbound : 2 * (population n + C * k) * c ≤
      2 * (1 + C * J) * a / occupancyScale n (δ n) := by
    have h4 : population n + C * k ≤ population n * (1 + C * J) := by
      nlinarith only [mul_le_mul_of_nonneg_left hk hC.le]
    have h5 : 2 * (population n + C * k) * c ≤ 2 * (population n * (1 + C * J)) * c :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) hc.le
    refine h5.trans_eq ?_
    rw [hcdef]
    field_simp
  linarith only [hle, hexp, hbound]

/-- For every fixed positive rank, some integer horizon beyond a prescribed
one puts the whole live cloud at or below that rank with probability tending
to one. -/
theorem fine_prefix_compact (M : Model d) {b : ℝ} (hb : 0 < b) (J₀ : ℕ) :
    ∃ J : ℕ, J₀ ≤ J ∧ Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      b < currentMass M n ω (completed n J)}) atTop (𝓝 0) := by
  set B : ℝ := max 0 (-log b) with hBdef
  have hB : 0 ≤ B := le_max_left ..
  have hrB : r B ≤ b := by
    have h1 : -B ≤ log b := by
      have := le_max_right 0 (-log b)
      linarith only [this]
    calc r B = exp (-B) := rfl
      _ ≤ exp (log b) := exp_le_exp.mpr h1
      _ = b := exp_log hb
  refine ⟨max J₀ (⌊B⌋₊ + 1), le_max_left .., ?_⟩
  have hH : B < ((max J₀ (⌊B⌋₊ + 1) : ℕ) : ℝ) := by
    refine (Nat.lt_floor_add_one B).trans_le ?_
    exact_mod_cast le_max_right J₀ (⌊B⌋₊ + 1)
  obtain ⟨C,_,hbd⟩ := hit_failure_bound (RefreshSchedule.gaussian M)
    (RefreshSchedule.gaussian_reversible M) hB hH 1 one_pos
  simp only [pow_one,RefreshSchedule.gaussian_currentMass] at hbd
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) (.of_forall fun n => ?_)
    ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop C)
  refine (measureReal_mono ?_).trans (hbd n)
  intro ω hω
  exact hrB.trans (le_of_lt hω)

end ParticleReview.Shrinking
