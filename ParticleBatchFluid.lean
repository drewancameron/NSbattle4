module

public import RefreshSchedule
public import RefreshBalance
public import FluidTrim
public import EvidenceCovarianceRegular

/-! # Discrete clock and fluid record for two simultaneous deaths

The deterministic cut for batch j+1 uses its right endpoint. The record through
batch j has constant density on the entire cut at its left endpoint.
See splitting.md §C, fluid check. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling EvidenceBounds
namespace ParticleReview.Batch
variable {d : ℕ}

def fraction (n : ℕ) : ℝ := 2 / population (n+1)

def step (n : ℕ) : ℝ := -Real.log (1 - fraction n)

def time (n j : ℕ) : ℝ := j * step n

theorem fraction_pos (n : ℕ) : 0 < fraction n := by
  unfold fraction population
  positivity

theorem fraction_lt_one (n : ℕ) : fraction n < 1 := by
  unfold fraction population
  rw [div_lt_one (by positivity)]
  simp
  positivity

theorem survivor_fraction (n : ℕ) :
    1 - fraction n = (↑(n+1 : ℕ) : ℝ) / population (n+1) := by
  unfold fraction population
  field_simp
  ring

theorem step_pos (n : ℕ) : 0 < step n :=
  neg_pos.mpr (Real.log_neg (sub_pos.mpr (fraction_lt_one n))
    (sub_lt_self _ (fraction_pos n)))

theorem time_nonneg (n j : ℕ) : 0 ≤ time n j :=
  mul_nonneg (Nat.cast_nonneg _) (step_pos n).le

theorem time_succ (n j : ℕ) : time n (j+1) = time n j + step n := by
  simp [time, add_mul]

theorem r_time_succ (n j : ℕ) :
    r (time n (j+1)) = r (time n j) * (1 - fraction n) := by
  unfold r
  rw [time_succ, neg_add, Real.exp_add, step, neg_neg,
    Real.exp_log (sub_pos.mpr (fraction_lt_one n))]

theorem r_time_lt (n j : ℕ) : r (time n (j+1)) < r (time n j) := by
  rw [time_succ]
  exact Real.exp_lt_exp.mpr (neg_lt_neg (lt_add_of_pos_right _ (step_pos n)))

/-- Prior initialization followed by j batches at the right grid endpoints. -/
def center (M : Model d) (n j : ℕ) (f : Point d → ℝ) : ℝ :=
  (∫ x, f x ∂M.prior) + fraction n *
    ∑ i ∈ Finset.range j, fluidLiveMean M (time n (i+1)) f

theorem center_succ (M : Model d) (n j : ℕ) (f : Point d → ℝ) :
    center M n (j+1) f = center M n j f +
      fraction n * fluidLiveMean M (time n (j+1)) f := by
  rw [center, Finset.sum_range_succ, mul_add, ← add_assoc, center]

theorem center_one (M : Model d) (n j : ℕ) :
    center M n j (fun _ => 1) = 1 + j * fraction n := by
  induction j with
  | zero => simp [center]
  | succ j ih =>
    rw [center_succ, ih, fluidLiveMean_one M (time_nonneg _ _), Nat.cast_succ]
    ring

theorem center_cut (M : Model d) (n j : ℕ) {q : ℝ} (hq : q ≤ r (time n j))
    (f : Point d → ℝ) :
    center M n j (cutTest M q f) = (∫ x, cutTest M q f x ∂M.prior) / r (time n j) := by
  induction j with
  | zero => simp [center, time, r]
  | succ j ih =>
    have he : cutTest M (r (time n (j+1))) (cutTest M q f) = cutTest M q f := by
      funext x
      by_cases hx : M.mass x < q
      · simp [cutTest, hx, hx.trans_le hq]
      · simp [cutTest, hx]
    rw [center_succ, ih (hq.trans (r_time_lt n j).le), fluidLiveMean, he, r_time_succ]
    have hr : 0 < r (time n j) := Real.exp_pos _
    have hp := sub_pos.mpr (fraction_lt_one n)
    field_simp
    ring

theorem center_next (M : Model d) (n j : ℕ) (f : Point d → ℝ) :
    center M n j (cutTest M (r (time n (j+1))) f) =
      (1 - fraction n) * fluidLiveMean M (time n (j+1)) f := by
  rw [center_cut M n j (r_time_lt n j).le, fluidLiveMean, r_time_succ]
  have hr : 0 < r (time n j) := Real.exp_pos _
  have hp := sub_pos.mpr (fraction_lt_one n)
  field_simp

theorem survivor_mass (M : Model d) (n j : ℕ) :
    center M n j (cutTest M (r (time n (j+1))) (fun _ => 1)) = 1 - fraction n := by
  rw [center_next, fluidLiveMean_one M (time_nonneg _ _), mul_one]

theorem center_next_refresh {M : Model d} (S : RefreshSchedule M) (hrev : S.Reversible)
    (n j : ℕ) {f : Point d → ℝ} (hf : BB f) :
    center M n j (cutTest M (r (time n (j+1)))
      (refreshProduct M S.moves (r (time n (j+1))) f)) =
        (1 - fraction n) * fluidLiveMean M (time n (j+1)) f := by
  rw [center_next, fluidLiveMean_refreshProduct M S.moves S.markov_moves
    (S.reversible_moves hrev) _ hf.meas hf.bound.choose_spec]

end ParticleReview.Batch
