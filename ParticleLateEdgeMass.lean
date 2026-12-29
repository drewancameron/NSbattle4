module

public import ParticleLateEdgeWindow
public import ParticleLateEdgeVisit

/-! # How often can half the live cloud reach the critical cut?

Split the visit probability at 4l units of time. The probability of
any early entrance is of order (1+l)exp(-2l). Entries after that
time have a limited opportunity to multiply before the strict stop.
The limit in the population is taken with l fixed. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private theorem edge_visit_cost (l : ℕ) (B C : ℝ) (hC : 0 ≤ C) (n : ℕ)
    (k : ℕ) (hk : r (log (population n) + (4*l+B)) ≤ remainingWeight n k) :
    let a := r (log (population n) + 2*l)
    let j := completed n ((4*l : ℕ) : ℝ)
    (population n + C*j)*a + C*a*remainingWeight n j / remainingWeight n k ≤
      (1 + C*(4*l) + C*exp B) * exp (-l:ℝ) * exp (-l:ℝ) := by
  intro a j
  have hp : 0 < population n := by unfold population; positivity
  have hj : (j : ℝ) ≤ population n * (4*l) := by
    unfold j completed
    push_cast
    exact Nat.floor_le (by positivity)
  have ha : 0 < a := exp_pos _
  have hq : 0 < r (log (population n) + (4*l+B)) := exp_pos _
  have hs : exp (-l:ℝ) * exp (-l:ℝ) = exp (-(2*l:ℝ)) := by rw [← exp_add]; ring_nf
  rw [mul_assoc _ (exp _) (exp _),hs,add_mul _ (C * exp B)]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hj hC)) ha.le).trans_eq ?_
    rw [← edge_volume n (2*l)]
    unfold a
    ring
  · refine (div_le_div_of_nonneg_left (by unfold remainingWeight; positivity) hq hk).trans_eq ?_
    rw [div_eq_iff hq.ne',show remainingWeight n j = _ from remainingWeight_integer n (4*l)]
    unfold a r
    push_cast
    rw [mul_assoc C,← exp_add,mul_assoc C,mul_assoc C,← exp_add,← exp_add]
    ring_nf

theorem edge_mass (c : ℝ) (hc : 0 < c) :
    ∀ᶠ l : ℕ in atTop, let δ := fun n => r (log (population n) + 4*l)
      ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
        1/2 ≤ liveMean M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n))
          (rankMark M (r (log (population n) + 2*l)))} ≤ c * exp (-l:ℝ) := by
  obtain ⟨C,hC,hv⟩ := gaussian_edge_visit M
  let B := -log M.evidence + 2
  have he : Tendsto (fun l : ℕ => exp (-l:ℝ)) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hle : Tendsto (fun l : ℕ => (l:ℝ) * exp (-l:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 one_pos).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := (he.const_mul (1 + C * exp B)).add (hle.const_mul (4*C))
  rw [mul_zero,mul_zero,zero_add] at hs
  filter_upwards [hs.eventually_lt_const (half_pos hc)] with l hl
  intro δ
  have hp (n) : 0 < δ n := exp_pos _
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero.comp (edge_log_top (4*l))
  choose t ht ht' _ using fun n => exists_unique_evidenceCrossing M (hp n)
  have hg (n) := (likelihood_gap_eq M _ _).mpr (ht' n)
  have hx := centre_log M hp hd ht hg
  have hu := crossing_lln (.gaussian M) (RefreshSchedule.gaussian_reversible M) hp hd ht hg
    zero_lt_one
  simp only [RefreshSchedule.gaussian_stopIndex] at hu
  filter_upwards [hx.eventually_lt_const (lt_add_one _),edge_growth (4*l+B),
    (edge_log_top (2*l)).eventually (eventually_ge_atTop 1),
    hu.eventually_lt_const (show 0 < c / 2 * exp (-l:ℝ) by positivity)] with n hn hk ha hi
  let k := completed n (log (population n) + (4*l+B))
  have hv' := (hv n (a := r (log (population n) + 2*l)) (exp_pos _)
    (exp_le_exp.mpr (neg_le_neg ha)) k hk.1 (completed n ((4*l:ℕ) : ℝ))).trans
    (edge_visit_cost l B C hC n k hk.2)
  have hsum := add_le_add hi.le hv'
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans (hsum.trans ?_))
  · intro ω hω
    by_cases hw : 1 ≤ |firstHitTime M (δ n) n ω - t n|
    · exact Or.inl (Or.inl hw)
    right
    refine ⟨_,Nat.le_floor ?_,hω⟩
    rw [← div_le_iff₀' (show 0 < population n by unfold population; positivity)]
    change firstHitTime M (δ n) n ω ≤ _
    simp only [δ,r,log_exp] at hn
    unfold B
    linarith only [hn,(abs_lt.mp (lt_of_not_ge hw)).2]
  · linarith only [mul_le_mul_of_nonneg_right hl.le (exp_pos (-l:ℝ)).le]

end ParticleReview.Shrinking
