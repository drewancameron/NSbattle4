module

public import ParticleHorizonLive
public import ParticleShrinkingTotal

/-! # A discounted bound for the signed quadrature projection

On each unit interval discount the record and live suprema over the
whole prefix through its right endpoint by the weight at its left endpoint. The exact-width comparison error is paid once,
including when the terminal cell is only partly observed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d}

private theorem integral_pieces {g : ℝ → ℝ} {Y : ℕ → ℝ}
    (hg : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable g volume 0 t)
    (hn : ∀ j, 0 ≤ Y j) (hb : ∀ j : ℕ, ∀ t ∈ Icc (j:ℝ) (j+1:ℝ), |g t| ≤ Y j)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 (k:ℝ)) :
    |∫ s in 0..t, g s| ≤ ∑ j ∈ Finset.range k, Y j := by
  induction k generalizing t with
  | zero =>
    have he : t = 0 := le_antisymm (by simpa using ht.2) ht.1
    simp [he]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    rcases le_total t (k:ℝ) with h | h
    · exact (ih ⟨ht.1,h⟩).trans (le_add_of_nonneg_right (hn k))
    have hk := Nat.cast_nonneg (α := ℝ) k
    have hu : t ≤ (k:ℝ) + 1 := by simpa using ht.2
    have hi : |∫ s in (k:ℝ)..t, g s| ≤ Y k := by
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := g) (a := (k:ℝ)) (b := t) (C := Y k) (fun s hs => by
          rw [uIoc_of_le h] at hs
          exact hb k s ⟨hs.1.le,hs.2.trans hu⟩)
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)] at hh
      exact hh.trans (mul_le_of_le_one_right (hn k) (by linarith only [hu]))
    rw [← intervalIntegral.integral_interval_sub_left (hg t ht.1) (hg k hk)] at hi
    have hh := abs_sub_le (∫ s in 0..t, g s) (∫ s in (0:ℝ)..k, g s) 0
    simp only [sub_zero] at hh
    rw [add_comm]
    exact hh.trans (add_le_add hi (ih ⟨hk,le_rfl⟩))

variable (S : RefreshSchedule M)

/-- Root-scaled suprema over [0,j+1], discounted at time j. -/
def discountedError (n : ℕ) (f : Point d → ℝ) (j : ℕ) : Noise M.toSamplerData n → ℝ :=
  exp (-(j:ℝ)) •
    (supError (j+1) (fun ω t => S.centeredRecord n ω t f) +
     supError (j+1) (fun ω t => markedLiveFluctuation S n ω t f))

/-- The last interval is included even for a grid endpoint observation. -/
theorem total_projection_sum (n : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (bf : ∀ x, |f x| ≤ B)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 (k:ℝ)) :
    |totalFluctuation S n ω t f| ≤ 3*B +
      2 * ∑ j ∈ Finset.range (k+1), discountedError S n f j ω := by
  let X := fun s => S.centeredRecord n ω s f
  let V := fun s => markedLiveFluctuation S n ω s f
  let g := fun s => r s * (X s - V s)
  let Y := fun j => discountedError S n f j ω
  have hB := (abs_nonneg _).trans (bf 0)
  have hb (j : ℕ) (s : ℝ) (hs : s ∈ Icc (j:ℝ) (j+1:ℝ)) :
      |r s * X s| ≤ Y j ∧ |g s| ≤ Y j := by
    let H := (j:ℝ)+1
    let u : ClockInterval H := ⟨s,(Nat.cast_nonneg _).trans hs.1,hs.2⟩
    have hx : |X s| ≤ supError H (fun ω t => S.centeredRecord n ω t f) ω := by
      apply le_ciSup (f := fun a : ClockInterval H => |X a|) _ u
      refine ⟨2*sqrt (population n)*(1+H)*B,forall_mem_range.mpr fun a => ?_⟩
      exact (S.abs_centeredRecord_le n ω a.2.1 hf bf).trans (by gcongr; exact a.2.2)
    have hv : |V s| ≤ supError H (fun ω t => markedLiveFluctuation S n ω t f) ω := by
      apply le_ciSup (f := fun a : ClockInterval H => |V a|) _ u
      refine ⟨sqrt (population n)*(B+B),forall_mem_range.mpr fun a => ?_⟩
      unfold V markedLiveFluctuation
      rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans
        (add_le_add (abs_liveMean S bf n ω _) (abs_fluidLiveMean M a.2.1 bf))) (sqrt_nonneg _)
    have hw : r s ≤ exp (-(j:ℝ)) := exp_le_exp.mpr (neg_le_neg hs.1)
    have haux {x : ℝ} (hxv : |x| ≤ |X s| + |V s|) : |r s*x| ≤ Y j := by
      rw [abs_mul,abs_of_pos (show 0 < r s from exp_pos _)]
      exact mul_le_mul hw (hxv.trans (add_le_add hx hv)) (abs_nonneg _) (exp_nonneg _)
    exact ⟨haux (le_add_of_nonneg_right (abs_nonneg _)),haux (abs_sub ..)⟩
  have hn (j : ℕ) : 0 ≤ Y j :=
    (abs_nonneg _).trans (hb j j ⟨le_rfl,le_add_of_nonneg_right zero_le_one⟩).1
  have hi := integral_pieces (g := g) (Y := Y)
    (fun _ hs => (marked_completed_projection S n ω hf bf hs).1) hn
    (fun j s hs => (hb j s hs).2) (k+1)
    (t := t) ⟨ht.1,ht.2.trans (by simp)⟩
  have hx := (hb ⌊t⌋₊ t ⟨Nat.floor_le ht.1,(Nat.lt_floor_add_one _).le⟩).1.trans
    (Finset.single_le_sum (f := Y) (fun j _ => hn j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_of_le ht.2))))
  have hmesh : 3*B / sqrt (population n) ≤ 3*B := div_le_self (by positivity) (by
    rw [one_le_sqrt]; unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
  have h := abs_sub_le (totalFluctuation S n ω t f) (r t * X t + ∫ s in 0..t, g s) 0
  simp only [sub_zero] at h
  rw [two_mul]
  exact h.trans (add_le_add ((marked_completed_projection S n ω hf bf ht.1).2.trans hmesh)
    ((abs_add_le ..).trans (add_le_add hx hi)))

end ParticleReview.Shrinking
