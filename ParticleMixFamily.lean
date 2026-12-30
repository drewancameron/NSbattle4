module

public import ParticleMixProduct
public import ParticleAdaptivePair

/-! # A one-dimensional net for a mixture of reversible attempts

The parameter is held fixed through the entire birth. At resolution j
the lower ends of the j+1 equal cells give a uniform operator error
at most 2T/(j+1). This includes the last cell at weight one. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Mix
variable {d : ℕ} {M : Model d}

theorem grid_error (j : ℕ) (p : Weight) :
    |p.val - (wordGridLower j (wordGridCell j p)).val| ≤ 1 / ((j:ℝ)+1) := by
  obtain ⟨hl,hu⟩ := wordGrid_covers j p
  rw [abs_of_nonneg (sub_nonneg.mpr hl),← wordGrid_width j (wordGridCell j p)]
  exact sub_le_sub_right hu _

variable (S : Bool → RefreshSchedule M) (R : Weight → RefreshSchedule M)
    (hR : ∀ p, (R p).Reversible)
    (he : ∀ p j, (R p).kernel j = kernel p (fun b => (S b).kernel j))

def family : WalkFamily M Weight where
  schedule := R
  reversible := hR
  rank := 1
  K := 2 * M.T
  K_nonneg := by positivity
  net j i := wordGridLower j (i 0)
  approx := by
    intro j p
    refine ⟨fun _ => wordGridCell j p,fun a f hf hb x => ?_⟩
    have hu : 1 / ((j:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    have hs : 1 / ((j:ℝ)+1) ≤ Real.sqrt (1 / ((j:ℝ)+1)) :=
      Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right (by positivity) hu)
    exact (product_lipschitz S R he p _ a hf hb x).trans
      (mul_le_mul_of_nonneg_left ((grid_error j p).trans hs) (by positivity))

@[simp] theorem family_schedule : (family S R hR he).schedule = R := rfl

@[simp] theorem family_rank : (family S R hR he).rank = 1 := rfl

@[simp] theorem family_K : (family S R hR he).K = 2 * M.T := rfl

theorem family_close (p q : Weight) {ε : ℝ} (h : 2 * M.T * |p.val - q.val| < ε) :
    (family S R hR he).Close p q ε :=
  ⟨_,h,fun a _ hf hb x => product_lipschitz S R he p q a hf hb x⟩

end ParticleReview.Mix
