module

public import ParticleLateCutoffLower
public import ParticleLateCutoffSum
public import ParticleLateCutoffNoise

/-! # Upper tail of the current Gaussian rank down to population scale

At every event before time 2 log N the maximum mass is at most a
constant times the assigned volume, apart from a probability of
order 1/(N a) at threshold a. This uses the strict cut even when
the maximum is attained by several live particles. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ}

theorem gaussian_cutoff_upper (M : Model d) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ (k : ℕ) {a : ℝ},
      0 < a → a ≤ 1 → (k:ℝ) ≤ 2 * population n * log (population n) →
      remainingWeight n k ≤ c * a →
      (runLaw M.toSamplerData n).real {ω | a ≤ (RefreshSchedule.gaussian M).currentMass n ω k} ≤
        C / (population n * a) := by
  obtain ⟨B,h⟩ := walkBound_exists M
  obtain ⟨A,hA,hs⟩ := gaussian_cutoff_sum M
  let c := exp (-2*B*A) / 4
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨D,hD,hd⟩ := gaussian_rank_tail M hc
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine ⟨c,A+D,hc,by positivity,?_⟩
  filter_upwards [hs,hN.eventually (eventually_ge_atTop (2*B))] with n hn hb
  intro k a ha ha' hk hw
  have hp : 0 < population n := by unfold population; positivity
  have hh := add_le_add (hn k hk) (hd n (a := a) ⟨ha,ha'⟩)
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans (hh.trans ?_))
  · intro ω hω
    apply or_iff_not_imp_left.mpr
    intro hs'
    have hu : ∑ i ∈ Finset.range (k+1), (RefreshSchedule.gaussian M).currentMass n ω i /
        population n ≤ A := le_of_not_gt hs'
    have hB := h.pos
    have ht := rank_total_lower h ha.le n hb ω (k+1)
    let S := RefreshSchedule.gaussian M
    have he := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hu (by linarith : -2*B ≤ 0))) ha.le
    have hv := rankMark_before S (a := a) (ω := ω) (i := k) hω (Nat.lt_succ_self k)
    have hv' : remainingWeight n (k+1) ≤ remainingWeight n k :=
      sub_nonneg.mp (eventWeight_succ_pos n k).le
    change c * a ≤ |gridTotal S (rankMark M a) n ω 0 - a| +
      lateNoiseSup S (rankMark M a) n 0 ω / sqrt (population n) + 4 / population n
    have hca := mul_pos hc ha
    unfold c at hw hca ⊢
    linarith only [ht,he,hv,hv',hw,hca]
  · rw [add_div]
    exact add_le_add (div_le_div_of_nonneg_left hA (by positivity)
      (mul_le_of_le_one_right hp.le ha')) le_rfl

end ParticleReview.Shrinking
