module

public import Challenge
import Mathlib.Tactic

/-! # Fourth moment control for a clipped ratio

Clipping at the population bounds the scaled error by a constant times
the population to the power 3/2 when the target is inside the interval.
A denominator error of fixed size then pays for that bound through its
scaled cube. Near the target denominator a linear bound suffices.
-/

@[expose] public section
noncomputable section
open NestedSampling

namespace ParticleReview.Intrinsic

def cap (n : ℕ) (x : ℝ) := max (-(population n)) (min (population n) x)

theorem cap_measurable (n : ℕ) : Measurable (cap n) :=
  measurable_const.max (measurable_const.min measurable_id)

theorem cap_eq {n : ℕ} {x : ℝ} (h : |x| ≤ population n) : cap n x = x :=
  (congrArg (max (-(population n))) (min_eq_right (abs_le.mp h).2)).trans
    (max_eq_right (abs_le.mp h).1)

theorem abs_cap_le (n : ℕ) (x : ℝ) : |cap n x| ≤ population n := by
  have hn : 0 ≤ population n := by unfold population; positivity
  exact abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hn) (min_le_left _ _)⟩

theorem cap_contract {n : ℕ} {c : ℝ} (hc : |c| ≤ population n) (x : ℝ) :
    |cap n x - c| ≤ |x - c| := by
  calc
    _ = |cap n x - cap n c| := by rw [cap_eq hc]
    _ ≤ |x - c| := by
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
      · simp
      refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ le_rfl)
      simp

private theorem cap_ratio {n : ℕ} {c A B Z : ℝ} (hc : |c| ≤ population n)
    (hZ : 0 < Z) (hB : |B - Z| < Z/2) :
    |Real.sqrt (population n) * (cap n (if B = 0 then 0 else A / B) - c)| ≤
      (2/Z * (1 + |c|)) * max |Real.sqrt (population n) * (A - Z * c)|
        |Real.sqrt (population n) * (B - Z)| := by
  have hb : Z/2 < B := by linarith [(abs_lt.mp hB).1]
  have hb' : 0 < B := by linarith
  let r := Real.sqrt (population n)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  let M := max |r * (A - Z*c)| |r * (B - Z)|
  rw [ite_eq_right hb'.ne',abs_mul,abs_of_nonneg hr]
  refine (mul_le_mul_of_nonneg_left (cap_contract hc (A/B)) hr).trans ?_
  calc
    r * |A/B - c| = |r * (A - Z*c) - r * (B - Z) * c| / B := by
      have eq : r * (A - Z*c) - r * (B - Z) * c = r * (A/B - c) * B := by
        field_simp
        ring
      rw [eq,abs_mul,abs_of_pos hb',mul_div_cancel_right₀ _ hb'.ne',abs_mul,abs_of_nonneg hr]
    _ ≤ (M + M * |c|) / (Z/2) := by
      refine div_le_div₀ (by unfold M; positivity) ?_ (by positivity) hb.le
      refine (abs_sub ..).trans (add_le_add (le_max_left _ _) ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
    _ = 2/Z * (1 + |c|) * M := by field_simp

theorem cap_bound (c : ℝ) {Z : ℝ} (hZ : 0 < Z) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (A B : ℝ),
      |Real.sqrt (population n) * (cap n (if B = 0 then 0 else A / B) - c)| ^ 4 ≤
        K * (1 + |Real.sqrt (population n) * (A - Z * c)| ^ 4 +
          |Real.sqrt (population n) * (B - Z)| ^ 4 +
          |Real.sqrt (population n) * (B - Z)| ^ 12) := by
  let C := max (|c| * (2 * |c|)) (max (2 * (2/Z)^3) (2/Z * (1 + |c|)))
  refine ⟨C^4,by positivity,fun n A B => ?_⟩
  let N := population n
  let r := Real.sqrt N
  let x := if B = 0 then 0 else A / B
  let u := |r * (A - Z*c)|
  let v := |r * (B - Z)|
  have hN : 1 ≤ N := by unfold N population; linarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hv : 0 ≤ v := abs_nonneg _
  have hu : 0 ≤ u := abs_nonneg _
  have hC : 0 ≤ C := by unfold C; positivity
  suffices h : |r * (cap n x - c)| ≤ C * max 1 (max (v^3) (max u v)) by
    refine (pow_le_pow_left₀ (abs_nonneg _) h 4).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    change max 1 (max (v^3) (max u v)) ^ 4 ≤ 1 + u^4 + v^4 + v^12
    rcases max_choice 1 (max (v^3) (max u v)) with he|he <;> rw [he]
    · simp only [one_pow]
      linarith [pow_nonneg hu 4,pow_nonneg hv 4,pow_nonneg hv 12]
    rcases max_choice (v^3) (max u v) with he|he <;> rw [he]
    · rw [← pow_mul,show 3 * 4 = (12 : ℕ) from rfl]
      linarith [pow_nonneg hu 4,pow_nonneg hv 4]
    rcases max_choice u v with he|he <;> rw [he] <;>
      linarith [pow_nonneg hu 4,pow_nonneg hv 4,pow_nonneg hv 12]
  have crude : |r * (cap n x - c)| ≤ r * (N + |c|) := by
    rw [abs_mul,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans
      (add_le_add (abs_cap_le n x) le_rfl)) hr
  rcases lt_or_ge N |c| with hc|hc
  · have hr' : r ≤ |c| := (Real.sqrt_le_self_iff.mpr (.inr hN)).trans hc.le
    exact crude.trans ((mul_le_mul hr' (show N + |c| ≤ 2 * |c| by linarith)
      (by linarith) (abs_nonneg _)).trans ((le_max_left _ _).trans
        (le_mul_of_one_le_right hC (le_max_left _ _))))
  rcases lt_or_ge |B - Z| (Z/2) with hb|hb
  · exact (cap_ratio hc hZ hb).trans (mul_le_mul
      ((le_max_right _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) (hu.trans (le_max_left _ _)) hC)
  have hr' : r ≤ 2/Z * v := by
    unfold v
    rw [abs_mul,abs_of_nonneg hr]
    calc
      r = 2/Z * (r * (Z/2)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hr) (by positivity)
  calc
    _ ≤ r * (N + |c|) := crude
    _ ≤ r * (2*N) := mul_le_mul_of_nonneg_left (by linarith) hr
    _ = 2 * r^3 := by rw [pow_succ,show r^2 = N from Real.sq_sqrt (by linarith)]; ring
    _ ≤ 2 * (2/Z * v)^3 := by gcongr
    _ = 2 * (2/Z)^3 * v^3 := by rw [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans (le_max_right _ _)) (by positivity) hC

end ParticleReview.Intrinsic
