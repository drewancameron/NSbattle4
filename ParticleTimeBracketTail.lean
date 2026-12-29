module

public import ParticleTimeBracketDefs
public import ParticleMeshShiftTail
import all ParticleTimeMomentSupportLaplace
import all ParticleMeshShiftTail

/-! # A one-sided error budget for a finite rank grid

At the deterministic mesh index, exceeding the grid by more than one
width forces the completed strict total at the upper rank cut to fall
below the actual scaled weight. An exponential Markov bound uses that
same weight before passing to the population limit. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ} (M : Model d) {x : Point d} {p u l : ℝ}

/-- The last powered level is j+1. Reaching the full scaled weight at
its strict rank cut suffices even if there are ties at other levels. -/
theorem rowGrid_cap (hp : 0 < p) (j n : ℕ) (ω : Noise M.toSamplerData n)
    (h : population n * remainingWeight n (meshIndex u n) ≤
      meshTotal M (((j:ℝ)+1)^p⁻¹) n ω (meshIndex u n)) :
    meshMoment M p n ω (meshIndex u n) ≤ rowGrid M p u j n ω + meshWidth j := by
  let k := meshIndex u n
  have hn : 0 < population n := by unfold population; positivity
  have hc := (meshTotal_bridge M (((j:ℝ)+1)^p⁻¹) n ω k).1.mpr h
  have hz : 0 ≤ currentMass M n ω k := by
    rw [← RefreshSchedule.gaussian_currentMass]
    exact ((RefreshSchedule.gaussian M).currentMass_bounds n ω k).1
  have hq := rpow_le_rpow (mul_nonneg hn.le hz) ((lt_div_iff₀' hn).mp hc).le hp.le
  rw [rpow_inv_rpow (by positivity) hp.ne',← meshSize_mul_width] at hq
  exact (meshGrid_error M hp (meshWidth_pos j).le (meshSize j) n ω k hq).2

/-- For each fixed finite grid, the limit superior of the error probabilities is
bounded above by the Laplace budget at every positive test parameter. -/
theorem rowGrid_tail (hx : M.V x = 0) (hp : 0 < p) (hu : 0 < u) (ht : 0 < l)
    (j : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      rowGrid M p u j n ω + meshWidth j < meshMoment M p n ω (meshIndex u n)} ≤
      budget M x p u l j + ε := by
  let a := ((j:ℝ)+1)^p⁻¹
  have ha : 0 ≤ a := rpow_nonneg (by positivity) _
  have hl := mesh_total_laplace_limit M hx u ha ht.le
  have hw := ((meshIndex_weight hu).const_mul (-l)).rexp
  have hb := hl.div hw (exp_pos _).ne'
  have heq : exp (-a * meshExponent M x l) / exp (-l * u) = budget M x p u l j := by
    rw [← exp_sub,budget]
    unfold a
    congr 1
    ring
  rw [heq] at hb
  filter_upwards [hb.eventually_le_const (lt_add_of_pos_right _ he)] with n hn
  let k := meshIndex u n
  let v := population n * remainingWeight n k
  have hi := shift_exp_integrable M a ht.le n k
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => exp_nonneg _)
    hi (exp (-l * v))
  refine (measureReal_mono ?_).trans (le_trans ((le_div_iff₀' (exp_pos _)).mpr hm) hn)
  intro ω hω
  have hs : meshTotal M a n ω k < v :=
    lt_of_not_ge fun h => (rowGrid_cap M hp j n ω h).not_gt hω
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs.le (neg_nonpos.mpr ht.le))

/-- Grid refinement sends the explicit budget to zero for each fixed
mass and every positive test parameter. -/
theorem budget_tendsto (x : Point d) (u : ℝ) (hp : 0 < p) (ht : 0 < l) :
    Tendsto (budget M x p u l) atTop (𝓝 0) := by
  have hj : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  have ha := ((tendsto_rpow_atTop (inv_pos.mpr hp)).comp hj).atTop_mul_const
    (meshExponent_pos M x ht)
  have hb := (tendsto_exp_neg_atTop_nhds_zero.comp ha).const_mul (exp (l * u))
  rw [mul_zero] at hb
  exact hb.congr fun j => by rw [budget,sub_eq_add_neg,exp_add]; rfl

end ParticleReview.Shrinking.TimeClosure
