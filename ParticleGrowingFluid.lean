module

public import ParticleGrowingBase
public import RefreshSchedule
public import RefreshBalance
public import FluidTrim
public import EvidenceCovarianceRegular

/-! # Discrete clock and fluid record for arbitrary batch widths

The deterministic cut for batch j+1 uses its right endpoint. The record through
batch j has constant density on the entire cut at its left endpoint.
See splitting.md §C, fluid check. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling EvidenceBounds
namespace ParticleReview.Growing
variable {d n : ℕ}

def step (k : Width n) : ℝ := -Real.log (1 - fraction k)

def time (k : Width n) (j : ℕ) : ℝ := j * step k

theorem survivor_fraction (k : Width n) :
    1 - fraction k = (↑(n-k.val+1 : ℕ) : ℝ) / population n := by
  have hN : 0 < population n := by unfold population; positivity
  unfold fraction
  field_simp
  unfold width population
  rw [Nat.cast_succ,Nat.cast_succ,Nat.cast_sub (Nat.le_of_lt_succ k.isLt)]
  ring

theorem step_pos (k : Width n) : 0 < step k :=
  neg_pos.mpr (Real.log_neg (sub_pos.mpr (fraction_lt_one k))
    (sub_lt_self _ (fraction_pos k)))

theorem time_nonneg (k : Width n) (j : ℕ) : 0 ≤ time k j :=
  mul_nonneg (Nat.cast_nonneg _) (step_pos k).le

theorem time_succ (k : Width n) (j : ℕ) : time k (j+1) = time k j + step k := by
  simp [time, add_mul]

theorem time_mono (k : Width n) : Monotone (time k) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (step_pos k).le

theorem r_time_mem (k : Width n) (j : ℕ) : r (time k j) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (time_nonneg k j))⟩

theorem r_time_succ (k : Width n) (j : ℕ) :
    r (time k (j+1)) = r (time k j) * (1 - fraction k) := by
  unfold r
  rw [time_succ, neg_add, Real.exp_add, step, neg_neg,
    Real.exp_log (sub_pos.mpr (fraction_lt_one k))]

theorem r_time_lt (k : Width n) (j : ℕ) : r (time k (j+1)) < r (time k j) := by
  rw [time_succ]
  exact Real.exp_lt_exp.mpr (neg_lt_neg (lt_add_of_pos_right _ (step_pos k)))

/-- Prior initialization followed by j batches at the right grid endpoints. -/
def center (M : Model d) (k : Width n) (j : ℕ) (f : Point d → ℝ) : ℝ :=
  (∫ x, f x ∂M.prior) + fraction k *
    ∑ i ∈ Finset.range j, fluidLiveMean M (time k (i+1)) f

theorem center_succ (M : Model d) (k : Width n) (j : ℕ) (f : Point d → ℝ) :
    center M k (j+1) f = center M k j f +
      fraction k * fluidLiveMean M (time k (j+1)) f := by
  rw [center, Finset.sum_range_succ, mul_add, ← add_assoc, center]

theorem center_one (M : Model d) (k : Width n) (j : ℕ) :
    center M k j (fun _ => 1) = 1 + j * fraction k := by
  induction j with
  | zero => simp [center]
  | succ j ih =>
    rw [center_succ, ih, fluidLiveMean_one M (time_nonneg _ _), Nat.cast_succ]
    ring

theorem center_cut (M : Model d) (k : Width n) (j : ℕ) {q : ℝ} (hq : q ≤ r (time k j))
    (f : Point d → ℝ) :
    center M k j (cutTest M q f) = (∫ x, cutTest M q f x ∂M.prior) / r (time k j) := by
  induction j with
  | zero => simp [center, time, r]
  | succ j ih =>
    have he : cutTest M (r (time k (j+1))) (cutTest M q f) = cutTest M q f := by
      funext x
      by_cases hx : M.mass x < q
      · simp [cutTest, hx, hx.trans_le hq]
      · simp [cutTest, hx]
    rw [center_succ, ih (hq.trans (r_time_lt k j).le), fluidLiveMean, he, r_time_succ]
    have hr : 0 < r (time k j) := Real.exp_pos _
    have hp := sub_pos.mpr (fraction_lt_one k)
    field_simp
    ring

theorem center_next (M : Model d) (k : Width n) (j : ℕ) (f : Point d → ℝ) :
    center M k j (cutTest M (r (time k (j+1))) f) =
      (1 - fraction k) * fluidLiveMean M (time k (j+1)) f := by
  rw [center_cut M k j (r_time_lt k j).le, fluidLiveMean, r_time_succ]
  have hr : 0 < r (time k j) := Real.exp_pos _
  have hp := sub_pos.mpr (fraction_lt_one k)
  field_simp

theorem survivor_mass (M : Model d) (k : Width n) (j : ℕ) :
    center M k j (cutTest M (r (time k (j+1))) (fun _ => 1)) = 1 - fraction k := by
  rw [center_next, fluidLiveMean_one M (time_nonneg _ _), mul_one]

theorem center_next_refresh {M : Model d} (S : RefreshSchedule M) (hrev : S.Reversible)
    (k : Width n) (j : ℕ) {f : Point d → ℝ} (hf : BB f) :
    center M k j (cutTest M (r (time k (j+1)))
      (refreshProduct M S.moves (r (time k (j+1))) f)) =
        (1 - fraction k) * fluidLiveMean M (time k (j+1)) f := by
  rw [center_next, fluidLiveMean_refreshProduct M S.moves S.markov_moves
    (S.reversible_moves hrev) _ hf.meas hf.bound.choose_spec]

end ParticleReview.Growing
