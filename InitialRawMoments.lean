module

public import InitialMomentBounds

/-! # Uniform moments of the singleton-horizon observation norm -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace NestedSampling
variable {d m l : ℕ}

/-- The finite initial observation vector has absolute moments of every order,
bounded independently of the row under the actual run laws. -/
theorem initial_fluctuation_norm_moments (M : Model d) (F : Tests M m l) (j : ℕ) :
    ∃ B : ℝ, ∀ n,
      Integrable (fun ω => ‖fluctuation M F n ω 0‖ ^ j) (runLaw M.toSamplerData n) ∧
      (∫ ω, ‖fluctuation M F n ω 0‖ ^ j ∂runLaw M.toSamplerData n) ≤ B := by
  classical
  let P (X : (n : ℕ) → Noise M.toSamplerData n → ℝ) :=
    ∃ B : ℝ, ∀ n, Integrable (fun ω => |X n ω| ^ j) (runLaw M.toSamplerData n) ∧
      (∫ ω, |X n ω| ^ j ∂runLaw M.toSamplerData n) ≤ B
  have hemp {f : Point d → ℝ} (hf : Measurable f) (hb : ∃ C, ∀ x, |f x| ≤ C) :
      P (fun n ω => Real.sqrt (population n) * (liveMean M.toSamplerData n ω 0 f -
        ∫ x, f x ∂M.prior)) := by
    obtain ⟨C,hC⟩ := hb
    exact initial_liveMean_moment_bound M.toSamplerData hf (fun x => abs_le.mp (hC x)) j
  let clock (n : ℕ) (ω : Noise M.toSamplerData n) :=
    Real.sqrt (population n) * (-Real.log (currentMass M n ω 0))
  have hclock {X : (n : ℕ) → Noise M.toSamplerData n → ℝ} (hm : ∀ n, Measurable (X n))
      (hb : ∀ n, ∀ᵐ ω ∂runLaw M.toSamplerData n, |X n ω| ≤ clock n ω) : P X := by
    refine ⟨j.factorial, fun n => ?_⟩
    obtain ⟨hi,he⟩ := initial_currentClock_moment M n j
    have hc : Integrable (fun ω => clock n ω ^ j) (runLaw M.toSamplerData n) := by
      simpa only [clock, mul_pow] using hi.const_mul (Real.sqrt (population n) ^ j)
    have hle := (hb n).mono fun ω hω => pow_le_pow_left₀ (abs_nonneg _) hω j
    have hx := hc.mono' ((continuous_abs.measurable.comp (hm n)).pow_const j).aestronglyMeasurable
      (by simpa only [Function.comp_apply, Real.norm_eq_abs, abs_pow, abs_abs] using hle)
    refine ⟨hx, (integral_mono_ae hx hc hle).trans ?_⟩
    simp only [clock, mul_pow, integral_const_mul, he]
    have hN : 1 ≤ population n := by dsimp [population]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hS : Real.sqrt (population n) ≤ population n := Real.sqrt_le_self_iff.mpr (Or.inr hN)
    rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < population n ^ j)]
    rw [mul_comm]
    gcongr
  have hcoord (c : Coord m l) : P (fun n ω => fluctuation M F n ω 0 c) := by
    simp_rw [initial_observation_decomposition]
    cases c with
    | record i =>
      simpa [initialFluctuationVector, initialObservationError, initialObservationTest] using
        hemp (F.record_measurable_bounded i).1 (F.record_measurable_bounded i).2
    | cut i | live i =>
      simpa [initialFluctuationVector, initialObservationError, initialObservationTest] using
        hemp (F.continuous_base i).measurable (F.bounded_base i)
    | evidence =>
      simpa [initialFluctuationVector, initialObservationError, initialObservationTest, F.likelihood_eq] using
        hemp (F.continuous_base F.likelihoodIndex).measurable (F.bounded_base F.likelihoodIndex)
    | revealed | revealedClock =>
      simp only [initialFluctuationVector, initialObservationError, initialObservationTest,
        liveMean, Finset.sum_const_zero, zero_div, integral_zero, sub_zero, mul_zero,
        add_zero, WithLp.ofLp_toLp]
      exact ⟨|0| ^ j, fun _ => ⟨integrable_const _, by simp⟩⟩
    | current | currentClock =>
      simp only [initialFluctuationVector, initialObservationError, initialObservationTest,
        liveMean, Finset.sum_const_zero, zero_div, integral_zero, sub_zero, mul_zero,
        zero_add, WithLp.ofLp_toLp]
      apply hclock
      · intro n
        first | exact ((measurable_currentMass_zero M n).sub_const _).const_mul _
              | exact (measurable_currentMass_zero M n).log.neg.const_mul _
      · intro n
        filter_upwards [ae_currentMass_zero_mem_Ioc M n] with ω hω
        have hlog := Real.log_le_sub_one_of_pos hω.1
        simp only [clock, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        first
        | rw [abs_of_nonpos (sub_nonpos.mpr hω.2)]
          exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
        | rw [abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos hω.1.le hω.2))]
  choose B hB using hcoord
  refine ⟨∑ c, B c, fun n => ?_⟩
  let X (ω : Noise M.toSamplerData n) := fluctuation M F n ω 0
  have hi := integrable_finsetSum Finset.univ (fun c _ => (hB c n).1)
  have hnorm (ω) : ‖X ω‖ ^ j ≤ ∑ c, |X ω c| ^ j := by
    let : Nonempty (Coord m l) := ⟨.current⟩
    obtain ⟨c,hc⟩ := (IsGreatest.pi_norm (X ω)).1
    change |X ω c| = ‖X ω‖ at hc
    rw [← hc]
    exact Finset.single_le_sum (f := fun c => |X ω c| ^ j)
      (fun _ _ => by positivity) (Finset.mem_univ c)
  have hm := (initial_observation_clt M F).forall_aemeasurable n
  have hx : Integrable (fun ω => ‖X ω‖ ^ j) (runLaw M.toSamplerData n) := hi.mono'
    (hm.norm.pow_const j).aestronglyMeasurable (ae_of_all _ fun ω => by simpa using hnorm ω)
  refine ⟨hx, (integral_mono hx hi hnorm).trans ?_⟩
  rw [integral_finsetSum _ fun c _ => (hB c n).1]
  exact Finset.sum_le_sum fun c _ => (hB c n).2

end NestedSampling
