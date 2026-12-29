module

public import ParticleTimeMomentSupportLaplace
public import ParticleTimeMomentExponent
import all ParticleTimeMomentSupportLaplace

/-! # Two tails of the strict total for translations of rank cuts

At a sufficiently large fixed cut, the total exceeds twice the target
mass with high probability. For any fixed number of short translations,
the total at their combined length is negligible compared with one
translation. First let the population grow at each fixed length.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d}

theorem meshExponent_pos (x : Point d) {t : ℝ} (ht : 0 < t) :
    0 < meshExponent M x t := by
  have hl (s : ℝ) : 0 < meshLoss M x t s := by
    have hs := meshExponent_scale_pos M x s
    unfold meshLoss
    positivity
  exact add_pos_of_pos_of_nonneg (hl 0) (integral_nonneg fun s =>
    mul_nonneg (mul_nonneg (exp_nonneg _) (sub_nonneg.mpr (rareHolding_mem_Icc M s x).2))
      (hl s).le)

private theorem shift_exp_integrable (a : ℝ) {t : ℝ} (ht : 0 ≤ t) (n k : ℕ) :
    Integrable (fun ω => exp (-t * meshTotal M a n ω k)) (runLaw M.toSamplerData n) := by
  refine .of_bound ((measurable_meshTotal M a n k).const_mul (-t)).exp.aestronglyMeasurable
    1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (exp_nonneg _)]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
    (meshTotal_nonneg ..))

variable (hx : M.V x = 0) (u : ℝ) {ε : ℝ}
include hx

/-- First fix a sufficiently large right endpoint, then increase the population. -/
theorem mesh_shift_large (he : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real
      {ω | meshTotal M R n ω (meshIndex u n) < 2*u} ≤ ε := by
  have ht : Tendsto (fun R : ℝ => exp (-R * meshExponent M x 1)) atTop (𝓝 0) := by
    simpa only [neg_mul,Function.comp_def,id_eq] using
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const
        (meshExponent_pos M x one_pos))
  obtain ⟨R,hR,hb⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (ht.eventually_lt_const (mul_pos (exp_pos (-(2*u))) he))).exists
  refine ⟨R,hR,?_⟩
  have hl := mesh_total_laplace_limit M hx u (zero_le_one.trans hR) zero_le_one
  filter_upwards [hl.eventually_le_const hb] with n hn
  have hi := shift_exp_integrable M R zero_le_one n (meshIndex u n)
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => exp_nonneg _) hi (exp (-(2*u)))
  refine (measureReal_mono ?_).trans (le_of_mul_le_mul_left (h.trans hn) (exp_pos _))
  intro ω hω
  change exp (-(2*u)) ≤ exp (-1 * meshTotal M R n ω (meshIndex u n))
  rw [neg_one_mul]
  exact exp_le_exp.mpr (neg_le_neg (le_of_lt hω))

/-- A test at inverse shift length detects increments of order h. The
sublinear exponent sends its expected loss to zero. -/
theorem mesh_shift_small (m : ℕ) {c : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real
      {ω | c*h < meshTotal M ((m:ℝ)*h) n ω (meshIndex u n)} ≤ ε := by
  have hp : 0 < 1 - exp (-c) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have ht : Tendsto (fun h : ℝ => -((m:ℝ)*h) * meshExponent M x h⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
    have h := ((meshExponent_sublinear_real M x).comp tendsto_inv_nhdsGT_zero).const_mul (-(m:ℝ))
    rw [mul_zero] at h
    exact h.congr fun h => by simp only [Function.comp_apply,div_inv_eq_mul]; ring
  have he' := ht.rexp.const_sub 1
  rw [exp_zero,sub_self] at he'
  filter_upwards [self_mem_nhdsWithin,he'.eventually_lt_const (mul_pos hp he)] with h hh hb
  change 0 < h at hh
  have hl := (mesh_total_laplace_limit M hx u (show 0 ≤ (m:ℝ)*h by positivity)
    (inv_nonneg.mpr hh.le)).const_sub 1
  filter_upwards [hl.eventually_le_const hb] with n hn
  let Y ω := meshTotal M ((m:ℝ)*h) n ω (meshIndex u n)
  let P := runLaw M.toSamplerData n
  have hi : Integrable (fun ω => exp (-h⁻¹ * Y ω)) P :=
    shift_exp_integrable M _ (inv_nonneg.mpr hh.le) n _
  have hi' : Integrable (fun ω => 1 - exp (-h⁻¹ * Y ω)) P :=
    (integrable_const _).sub hi
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω =>
    sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (inv_nonneg.mpr hh.le)) (meshTotal_nonneg M ((m:ℝ)*h) n ω (meshIndex u n)))))
      hi' (1 - exp (-c))
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul] at hmark
  refine (measureReal_mono ?_).trans (le_of_mul_le_mul_left (hmark.trans hn) hp)
  intro ω hω
  refine sub_le_sub_left (exp_le_exp.mpr ?_) _
  rw [neg_mul,neg_le_neg_iff,← div_eq_inv_mul]
  exact (le_div_iff₀ hh).mpr (le_of_lt hω)

end ParticleReview.Shrinking
