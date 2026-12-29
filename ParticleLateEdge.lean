module

public import ParticleLateEdgeMass
public import ParticleLateStopMedian

/-! # A strict median discrepancy at d = 4b

The tolerance is a sufficiently small fixed multiple of 1/N. Even a
positive interval above zero lies below the median of the scaled time
advance. This rules out a centered Gaussian limit of any variance. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

theorem shrinking_time_boundary_margin (M : Model d) (hdim : (d:ℝ) = 4*M.b) :
    ∃ l : ℕ, let δ := fun n => r (log (population n) + 4*l)
      (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ t : ℕ → ℝ, (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) →
        ∃ ξ u : ℝ, 0 < ξ ∧ 0 < u ∧ ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
          sqrt (population n) * (t n - firstHitTime M (δ n) n ω) ≤ u} ≤ 1/2 - ξ := by
  obtain ⟨c,hc,hm⟩ := shrinking_time_median_margin M
  obtain ⟨a,A,ha,hA,hh⟩ := edge_deficits M hdim
  have he : Tendsto (fun l : ℕ => exp (-l:ℝ)) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨l,hl,h₁,h₂⟩ := ((edge_mass M (c*a) (mul_pos hc ha)).and
    (((he.const_mul a).eventually_lt_const (show a*0 < 1 by simp)).and
      ((he.const_mul A).eventually_lt_const (show A*0 < a/4 by rw [mul_zero]; positivity)))).exists
  refine ⟨l,?_⟩
  intro δ
  have hp (n) : 0 < δ n := exp_pos _
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero.comp (edge_log_top (4*l))
  refine ⟨hp,hd,?_⟩
  intro t ht
  let e := a * exp (-l:ℝ)
  have hpos : 0 < e := mul_pos ha (exp_pos _)
  refine ⟨c * e,e/4,mul_pos hc hpos,by positivity,hm hp hd ht hpos h₁.le ?_ ?_⟩
  · filter_upwards [hl,(hh l).1] with n hn h
    exact (measureReal_mono (fun ω hω => h ω hω)).trans (hn.trans_eq (mul_assoc ..))
  · filter_upwards [(hh l).2 t ht] with n hn
    apply hn.trans
    exact (mul_le_mul_of_nonneg_right h₂.le (exp_pos _).le).trans_eq (by unfold e; ring)

end ParticleReview.Shrinking
