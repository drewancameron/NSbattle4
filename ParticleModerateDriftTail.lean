module

public import ParticleModerateDriftMoment

/-! # Exponential tails from moments at the moderate speed -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Moderate
variable {d : ℕ} {h : ℕ → ℝ} {H : ℝ}

theorem Scale.order_four (hh : Scale h) :
    ∀ᶠ n in atTop, (order h n : ℝ) ≤ 4 * h n ^ 2 := by
  filter_upwards [hh.order_le] with n hn
  linarith [sq_nonneg (h n)]

theorem le_sup_record (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) :
    |centeredRecord M n ω t f| ≤ supError H (fun ω s => centeredRecord M n ω s f) ω := by
  apply le_ciSup (f := fun s : ClockInterval H => |centeredRecord M n ω s f|)
    _ (⟨t,ht⟩ : ClockInterval H)
  refine ⟨2 * Real.sqrt (population n) * (1+H) * C,forall_mem_range.mpr fun s => ?_⟩
  exact (abs_centeredRecord_le M n ω s.2.1 hf hC).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [s.2.2]) (by positivity))
      ((abs_nonneg _).trans (hC 0)))

theorem tight_of_moment {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (hh : Scale h) {X : ∀ n, Ω n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ᶠ n in atTop, MemLp (X n) (order h n) (μ n) ∧
        lpNorm (X n) (order h n) (μ n) ≤ B*h n) :
    ∀ L : ℝ, 0 < L → ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop,
      (μ n).real {ω | A*h n ≤ |X n ω|} ≤ Real.exp (-L * h n ^ 2) := by
  intro L hL
  let A := (B+1)/Real.exp (-L)
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A,ha,?_⟩
  filter_upwards [hh.pos,hm] with n hn hm'
  let p := order h n
  have hp : 0 < p := order_pos h n
  have hX := hm'.1
  have he : lpNorm (X n) p (μ n) ^ p = ∫ ω, ‖X n ω‖ ^ p ∂μ n := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp)
      hX.aestronglyMeasurable, ENNReal.toReal_natCast]
    simp only [Real.rpow_natCast]
    exact Real.rpow_inv_natCast_pow (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _) hp.ne'
  have hm'' := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => pow_nonneg
    (norm_nonneg (X n ω)) p) (hX.integrable_norm_pow hp.ne') ((A*h n)^p)
  rw [← he] at hm''
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (A*h n)^p)).mp
  calc
    (A*h n)^p * (μ n).real {ω | A*h n ≤ |X n ω|} ≤ (A*h n)^p * (μ n).real {ω | (A*h n)^p ≤ ‖X n ω‖^p} :=
      mul_le_mul_of_nonneg_left (measureReal_mono (by
        intro ω hω
        exact pow_le_pow_left₀ (show 0 ≤ A*h n by positivity) hω p)) (by positivity)
    _ ≤ lpNorm (X n) p (μ n) ^ p := hm''
    _ ≤ ((A*h n)*Real.exp (-L))^p := by
      apply pow_le_pow_left₀ lpNorm_nonneg (hm'.2.trans _)
      rw [mul_right_comm,show A * Real.exp (-L) = B+1 from div_mul_cancel₀ _
        (Real.exp_pos _).ne']
      nlinarith
    _ ≤ (A*h n)^p * Real.exp (-L * h n ^ 2) := by
      rw [mul_pow,← Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith [show h n ^ 2 ≤ (p : ℝ) from order_ge h n])) (by positivity)

end ParticleReview.Moderate
