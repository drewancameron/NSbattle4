module

public import ParticleBandHighNoiseBernstein
public import ParticleBandHighNoiseCov
public import ParticleBandHighBound

/-! # Positive exponential excess for a small mark

A single deterministic Bernstein parameter controls every completed event.
The price for the excess is linear in the maximum of the completed rank
total. Its coefficient is small enough to close the estimate at that mark. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking.High
variable {d : ℕ} {M : Model d} {a C : ℝ} {f : Point d → ℝ}

theorem mesh_le_scale (n : ℕ) (ha : 0 ≤ a) :
    1 ≤ sqrt (a+1/population n) * sqrt (population n) := by
  have hN : 0 < population n := by unfold population; positivity
  rw [← sqrt_mul (by positivity),one_le_sqrt,add_mul,div_mul_cancel₀ _ hN.ne']
  exact le_add_of_nonneg_left (by positivity)

private theorem crossing (ha : a ∈ Icc (0:ℝ) 1) (hC : 0 ≤ C)
    (hc : ∀ q x, replacementTest M q (rankMark M a) x ≤ rankMark M a x + C*a)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) (hs : ∀ x, a ≤ M.mass x → f x = 0)
    (n : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (ht : θ ≤ 1/4) (u : ℝ) :
    let S := RefreshSchedule.gaussian M
    let W := fun ω => rankTop M a n ω + (2 / population n + C*a)
    (runLaw M.toSamplerData n).real {ω | ∃ k, u <
      θ * sqrt (population n) * lateNoise S f n 0 k ω - θ^2 * population n * W ω} ≤ exp (-u) := by
  intro S W
  let g := discounted n f
  have hN : 0 < population n := by unfold population; positivity
  have ha0 := ha.1
  have hg (i : ℕ) : Measurable (g i) := hf.const_mul _
  have bg (i : ℕ) (x) : |g i x| ≤ 1 := (abs_discounted bf n i x).trans
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (by positivity)))
  have hc0 : 0 ≤ bernsteinCoeff θ 1 := div_nonneg (sq_nonneg _) (by linarith)
  have hcle : bernsteinCoeff θ 1 ≤ θ^2 :=
    div_le_self (sq_nonneg _) (by linarith)
  refine (measureReal_mono ?_).trans
    (compensated_crossing S n hg bg hθ (by linarith) u)
  rintro ω ⟨k,hk⟩
  have hW : 0 ≤ W ω := add_nonneg (rankTop_nonneg ..) (by positivity)
  have hq := (mul_le_mul_of_nonneg_left (discounted_variance ha hC hc hf bf hs n k ω)
    hc0).trans (mul_le_mul_of_nonneg_right hcle (mul_nonneg hN.le hW))
  refine ⟨k,exp_le_exp.mpr (hk.le.trans ?_)⟩
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,lateNoise,
    Nat.Ico_zero_eq_range,mul_assoc θ,mul_div_cancel₀ _ (sqrt_pos.mpr hN).ne',mul_assoc (θ^2)]
  exact sub_le_sub le_rfl hq

theorem positive_excess (ha : a ∈ Icc (0:ℝ) 1) (hC : 0 ≤ C)
    (hc : ∀ q x, replacementTest M q (rankMark M a) x ≤ rankMark M a x + C*a)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) (hs : ∀ x, a ≤ M.mass x → f x = 0)
    (n : ℕ) :
    let s := sqrt (a+1/population n)
    ∃ U : Noise M.toSamplerData n → ℝ, Cap (runLaw M.toSamplerData n) U 12 ∧
      (∀ ω, 0 ≤ U ω) ∧ ∀ ω k, lateNoise (.gaussian M) f n 0 k ω ≤
        4*s*U ω + (rankTop M a n ω + (2 / population n + C*a))/(4*s) := by
  intro s
  let S := RefreshSchedule.gaussian M
  let μ := runLaw M.toSamplerData n
  let R := sqrt (population n)
  let θ := 1 / (4*s*R)
  let W := fun ω => rankTop M a n ω + (2 / population n + C*a)
  let X := lateNoise S f n 0
  let E := fun k ω => max 0 (θ * R * X k ω - θ^2 * population n * W ω)
  let U := fun ω => ⨆ k, E k ω
  have ha0 := ha.1
  have hN : 0 < population n := by unfold population; positivity
  have hs0 : 0 < s := by unfold s; positivity
  have hr : 0 < R := sqrt_pos.mpr hN
  have hθ : 0 < θ := by unfold θ; positivity
  have ht : θ ≤ 1/4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have h : 1 ≤ s*R := mesh_le_scale n ha0
    linarith
  have hW (ω) : 0 ≤ W ω := add_nonneg (rankTop_nonneg ..) (by positivity)
  have he (ω) : BddAbove (range fun k => E k ω) := by
    let B := remainingWeight n 0 * (population n * (2*1)) / R
    have hb : 0 ≤ B := by have : 0 < remainingWeight n 0 := exp_pos _; unfold B; positivity
    refine ⟨θ * R * B,forall_mem_range.mpr fun k => max_le (by positivity) ?_⟩
    exact (sub_le_self _ (mul_nonneg (by positivity) (hW ω))).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_lateNoise_le S bf n 0 k ω))
        (by positivity))
  have hU (ω) : 0 ≤ U ω := Real.iSup_nonneg fun _ => le_max_left _ _
  have hXm (k) : Measurable (X k) :=
    ((lateNoise_martingale S hf bf n 0).stronglyAdapted k).measurable.mono
      ((completedFiltration M.toSamplerData n).le _) le_rfl
  have hWm : Measurable W := (measurable_rankTop M a n).add_const _
  have hUm : Measurable U := Measurable.iSup fun k =>
    measurable_const.max (((hXm k).const_mul _).sub (hWm.const_mul _))
  have htail (u : ℝ) (hu : 0 < u) : μ.real {ω | u < U ω} ≤ exp (-u) := by
    refine (measureReal_mono ?_).trans (crossing ha hC hc hf bf hs n hθ.le ht u)
    intro ω hω
    change u < U ω at hω
    by_contra h
    apply (not_le_of_gt hω)
    exact ciSup_le fun k => max_le hu.le (le_of_not_gt fun hh => h ⟨k,hh⟩)
  obtain ⟨hi,hb⟩ := lpNorm_le_nat_of_exp_tail 12 (by decide) hUm hU htail
  norm_num only [Nat.cast_ofNat] at hi hb
  refine ⟨U,⟨_,hi,hb,fun _ => le_rfl⟩,hU,?_⟩
  intro ω k
  have h : θ * R * X k ω - θ^2 * population n * W ω ≤ U ω :=
    (le_max_right _ _).trans (le_ciSup (he ω) k)
  have he₁ : θ * R = 1/(4*s) := by unfold θ; field_simp
  have he₂ : θ^2 * population n = (1/(4*s))^2 := by
    rw [← he₁,mul_pow,show R^2 = population n from sq_sqrt hN.le]
  rw [he₁,he₂] at h
  have h' := (sub_le_iff_le_add.mp h)
  rw [one_div,inv_mul_le_iff₀ (by positivity),mul_add] at h'
  refine h'.trans_eq ?_
  change _ + _ = _ + W ω / (4*s)
  field_simp

end ParticleReview.Shrinking.High
