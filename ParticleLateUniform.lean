module

public import ParticleLateVariation
public import ParticleHorizonTotalMoment
import RefreshGaussianRows
import EvidenceProjection

/-! # A root-population estimate uniform in the event and the mark

Use a single fixed initial horizon. Beyond that horizon the coefficient
of the row error in the variation bound is at most one half. Iterating
this improvement separately on each row removes the trivial starting
bound, which would grow like the square root of the population.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {n : ℕ} {f : Point d → ℝ} {A B C η : ℝ}

theorem remainingWeight_integer (n l : ℕ) :
    remainingWeight n (completed n l) = Real.exp (-(l:ℝ)) := by
  have he : completed n l = (n+2)*l := by
    rw [completed,show population n * l = (↑((n+2)*l : ℕ) : ℝ) by simp [population],
      Nat.floor_natCast]
  rw [he,remainingWeight]
  push_cast
  rw [neg_div,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) + 2 ≠ 0)]

private theorem prefix_bound (S : RefreshSchedule M) (bf : ∀ x, |f x| ≤ 1)
    (ω : Noise M.toSamplerData n) (l : ℕ) {i : ℕ} (hi : i ≤ completed n l) :
    Real.sqrt (population n) * |gridTotal S f n ω i - ∫ x, f x ∂M.prior| ≤
      |supError l (fun ω t => totalFluctuation S n ω t f) ω| := by
  have hn : 0 < population n := by unfold population; positivity
  have hiH : (i:ℝ) / population n ≤ l := by
    rw [div_le_iff₀ hn,mul_comm]
    exact (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))
  let t : ClockInterval l := ⟨i / population n,by positivity,hiH⟩
  have hs : BddAbove (range fun t : ClockInterval l => |totalFluctuation S n ω t f|) :=
    ⟨_,forall_mem_range.mpr fun u => totalFluctuation_bound S bf n ω u⟩
  apply le_trans _ ((le_ciSup hs t).trans (le_abs_self _))
  rw [totalFluctuation,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  change _ ≤ |gridTotal S f n ω (completed n (i / population n)) - ∫ x, f x ∂M.prior|
  rw [completed_grid]

variable {S : RefreshSchedule M}

private theorem improve (h : ScheduleBound S C) (hη : η ∈ Icc (0:ℝ) (r 1))
    (he : η * (10+10*C) ≤ 1/2) (l : ℕ) (hv : 2 * Real.exp (-(l:ℝ)) ≤ η^2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ∀ a : ℝ, 0 ≤ a →
      TotalControl S n (a / Real.sqrt (population n)) →
      TotalControl S n ((K + (1+a)/2) / Real.sqrt (population n)) := by
  obtain ⟨K,hK,hk⟩ := horizon_total S (h.rev) 2 (by decide) 1
  refine ⟨K * Real.exp ((recordExponent M - 1) * l),by positivity,?_⟩
  intro n a ha hc f hf bf k
  have hr : 0 < Real.sqrt (population n) := by unfold population; positivity
  have ht := hk l n hf bf
  norm_num only [Nat.cast_ofNat] at ht
  have hl := hc.scheduled_variation (by positivity) h hf bf hη (completed n l) k
    (by rwa [remainingWeight_integer])
  rw [mul_div_cancel₀ _ hr.ne'] at hl
  have hx := (L2Cap.of_norm ht.1 ht.2).add (hl.weaken
    (show η * (10+10*C) * (1+a) ≤ (1+a)/2 by
      linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ 1+a by positivity)]))
  rw [div_eq_inv_mul]
  apply (hx.mul (inv_nonneg.mpr hr.le)).upper
  intro ω
  rw [← div_eq_inv_mul,le_div_iff₀' hr]
  rcases le_total k (completed n l) with hi|hi
  · refine (prefix_bound S bf ω l hi).trans (le_add_of_nonneg_right ?_)
    exact Real.iSup_nonneg fun _ => by split <;> first | apply abs_nonneg | exact le_rfl
  have hle := le_lateGap S bf ω hi (le_refl k)
  rw [abs_mul,abs_of_nonneg hr.le,abs_sub_comm] at hle
  apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (gridTotal S f n ω (completed n l)) _) hr.le).trans
  rw [mul_add,add_comm,abs_sub_comm (gridTotal S f n ω k)]
  exact add_le_add (prefix_bound S bf ω l le_rfl) hle

/-- Uniform over all deterministic event indices and all deterministic
unit-bounded measurable marks, both chosen outside the row L² norm. -/
theorem ScheduleBound.total_control (h : ScheduleBound S C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, TotalControl S n (K / Real.sqrt (population n)) := by
  have hC := h.pos
  let η := min (r 1) ((1/2) / (10+10*C))
  have hη : 0 < η := lt_min (Real.exp_pos _) (by positivity)
  have he : η * (10+10*C) ≤ 1/2 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have ht : Tendsto (fun l : ℕ => 2 * Real.exp (-(l:ℝ))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul 2
  obtain ⟨l,hl⟩ := (ht.eventually_lt_const (pow_pos hη 2)).exists
  obtain ⟨K,hK,hk⟩ := improve h ⟨hη.le,min_le_left ..⟩ he l hl.le
  refine ⟨2*(K+1)+1,by positivity,fun n => ?_⟩
  let R := Real.sqrt (population n)
  have hr : 0 < R := by unfold R population; positivity
  let a (i : ℕ) := 2*(K+1) + (1/2:ℝ)^i * (2*R)
  have hb (i : ℕ) : TotalControl S n (a i / R) := by
    induction i with
    | zero =>
      intro f hf bf k
      apply (TotalControl.trivial S n hf bf k).weaken
      rw [le_div_iff₀ hr]
      unfold a
      rw [pow_zero,one_mul]
      linarith
    | succ i ih =>
      intro f hf bf k
      apply (hk n (a i) (by unfold a; positivity) ih hf bf k).weaken
      apply div_le_div_of_nonneg_right _ hr.le
      unfold a
      rw [pow_succ]
      linarith
  have hu : Tendsto (fun i : ℕ => (1/2:ℝ)^i * (2*R)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (2*R)
  obtain ⟨i,hi⟩ := (hu.eventually_lt_const zero_lt_one).exists
  intro f hf bf k
  exact (hb i hf bf k).weaken (div_le_div_of_nonneg_right (add_le_add le_rfl hi.le) hr.le)

theorem gaussian_total_control (M : Model d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, TotalControl (.gaussian M) n (K / Real.sqrt (population n)) := by
  obtain ⟨_,h⟩ := walkBound_exists M
  exact h.schedule.total_control

end ParticleReview.Shrinking
