module

public import ParticleShrinkingInfiniteStop
public import ParticleShrinkingLive

/-! # The range of late completed totals on a single stream

After event j every later deletion and live label has mass at most the
current maximum, including all ties. The remaining weight multiplies the
oscillation of the mark on that closed sublevel. No reversibility or
measurability of the mark is needed for the pathwise comparison.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {f : Point d → ℝ}
  {n : ℕ} {ω : Noise M.toSamplerData n} {j k : ℕ} {a b c B : ℝ}

private theorem liveMean_of_range
    (hf : ∀ x, M.mass x ≤ S.currentMass n ω j → f x ∈ Icc a b) (hk : j ≤ k) :
    S.liveMean n ω k f ∈ Icc a b := by
  have h (i : Label n) := hf _ ((S.mass_live_le_currentMass n ω k i).trans
    (S.antitone_currentMass n ω hk))
  have hN : 0 < (n+2:ℝ) := by positivity
  constructor
  · apply (le_div_iff₀ hN).mpr
    calc
      _ = ∑ _ : Label n, a := by simp [Label, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => (h i).1
  · apply (div_le_iff₀ hN).mpr
    calc
      _ ≤ ∑ _ : Label n, b := Finset.sum_le_sum fun i _ => (h i).2
      _ = _ := by simp [Label, mul_comm]

/-- The entire post-j contribution stays in one interval of length
`remainingWeight n j * (b - a)`. The endpoints need only bound the mark
on the region still accessible at j. -/
theorem gridTotal_tail_range
    (hf : ∀ x, M.mass x ≤ S.currentMass n ω j → f x ∈ Icc a b) (hk : j ≤ k) :
    gridTotal S f n ω k - gridTotal S f n ω j ∈
      Icc (remainingWeight n j * (a - S.liveMean n ω j f))
        (remainingWeight n j * (b - S.liveMean n ω j f)) := by
  have hd (i) (hi : i ∈ Finset.Ico j k) :=
    hf (S.deleted n ω (i+1)) ((S.mass_deleted_succ n ω i).trans_le
      (S.antitone_currentMass n ω (Finset.mem_Ico.mp hi).1))
  have hl := liveMean_of_range S hf hk
  have hw : 0 ≤ remainingWeight n k := (Real.exp_pos _).le
  have he (x : ℝ) :
      ∑ i ∈ Finset.Ico j k, eventWeight n (i+1) * x =
        (remainingWeight n j - remainingWeight n k) * x := by
    rw [← Finset.sum_mul,Finset.sum_Ico_eq_sub _ hk,sum_eventWeight,sum_eventWeight]
    ring
  rw [gridTotal,gridTotal,add_sub_add_comm,← Finset.sum_Ico_eq_sub _ hk]
  constructor
  · refine le_trans ?_ (add_le_add (Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hd i hi).1 (eventWeight_succ_pos n i).le)
      (sub_le_sub (mul_le_mul_of_nonneg_left hl.1 hw) le_rfl))
    rw [he]
    exact le_of_eq (by ring)
  · refine le_trans (add_le_add (Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hd i hi).2 (eventWeight_succ_pos n i).le)
      (sub_le_sub (mul_le_mul_of_nonneg_left hl.2 hw) le_rfl)) ?_
    rw [he]
    exact le_of_eq (by ring)

theorem gridTotal_tail_oscillation
    (hf : ∀ x, M.mass x ≤ S.currentMass n ω j → f x ∈ Icc a b) (hk : j ≤ k) :
    |gridTotal S f n ω k - gridTotal S f n ω j| ≤ remainingWeight n j * (b - a) := by
  have hw : 0 ≤ remainingWeight n j := (Real.exp_pos _).le
  have hl := liveMean_of_range S hf le_rfl
  have hh := gridTotal_tail_range S hf hk
  apply abs_le.mpr
  constructor
  · rw [← mul_neg,neg_sub]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hl.2) hw).trans hh.1
  · exact hh.2.trans (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hl.1) hw)

/-- The infinite sum only needs a global bound to justify convergence. -/
theorem infiniteTotal_tail_oscillation (bf : ∀ x, |f x| ≤ B)
    (hf : ∀ x, M.mass x ≤ S.currentMass n ω j → f x ∈ Icc a b) :
    |infiniteTotal S f n ω - gridTotal S f n ω j| ≤ remainingWeight n j * (b - a) := by
  apply le_of_tendsto ((gridTotal_tendsto_infiniteTotal S bf n ω).sub_const _).abs
  filter_upwards [eventually_ge_atTop j] with k hk
  exact gridTotal_tail_oscillation S hf hk

/-- Strict clearance freezes a completed total whose mark is constant
above that level, even if there are copies of the maximum live mass. -/
theorem gridTotal_eq_of_cut (hf : ∀ x, M.mass x < r b → f x = c)
    (hj : S.currentMass n ω j < r b) (hk : j ≤ k) :
    gridTotal S f n ω k = gridTotal S f n ω j := by
  have h : ∀ x, M.mass x ≤ S.currentMass n ω j → f x ∈ Icc c c :=
    fun x hx => by rw [hf x (hx.trans_lt hj)]; exact ⟨le_rfl,le_rfl⟩
  simpa [sub_eq_zero] using gridTotal_tail_oscillation S h hk

theorem infiniteTotal_eq_of_cut (bf : ∀ x, |f x| ≤ B) (hf : ∀ x, M.mass x < r b → f x = c)
    (hj : S.currentMass n ω j < r b) :
    infiniteTotal S f n ω = gridTotal S f n ω j := by
  have h : ∀ x, M.mass x ≤ S.currentMass n ω j → f x ∈ Icc c c :=
    fun x hx => by rw [hf x (hx.trans_lt hj)]; exact ⟨le_rfl,le_rfl⟩
  simpa [sub_eq_zero] using infiniteTotal_tail_oscillation S bf h

theorem likelihood_tail_range (n j : ℕ) (ω : Noise M.toSamplerData n) :
    ∀ x, M.mass x ≤ S.currentMass n ω j →
      M.likelihood x ∈ Icc (M.likelihoodMass (S.currentMass n ω j)) 1 := by
  intro x hx
  refine ⟨?_,M.likelihood_le_one x⟩
  rw [← S.mass_deleted_succ n ω j, M.likelihoodMass_mass, ← not_lt,
    M.likelihood_lt_iff_mass_lt, S.mass_deleted_succ]
  exact hx.not_gt

theorem gridTotal_likelihood_tail (hk : j ≤ k) (ω : Noise M.toSamplerData n) :
    |gridTotal S M.likelihood n ω k - gridTotal S M.likelihood n ω j| ≤
      remainingWeight n j * (1 - M.likelihoodMass (S.currentMass n ω j)) :=
  gridTotal_tail_oscillation S (likelihood_tail_range S n j ω) hk

theorem infiniteTotal_likelihood_tail (ω : Noise M.toSamplerData n) (j : ℕ) :
    |infiniteTotal S M.likelihood n ω - gridTotal S M.likelihood n ω j| ≤
      remainingWeight n j * (1 - M.likelihoodMass (S.currentMass n ω j)) :=
  infiniteTotal_tail_oscillation S (PositivePayoff.likelihood M).bounded
    (likelihood_tail_range S n j ω)

end ParticleReview.Shrinking
