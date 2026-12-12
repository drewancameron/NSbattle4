module

public import ShellConsequences
public import RecordSpatialBound
public import InitialCovariance

/-! # Second moment of the backward driving field (G2T.52) -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace NestedSampling
variable {d : ℕ}

/-- The factorial bound summed on the physical shell, uniformly in position. -/
theorem abs_backward_le_exp (M : Model d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) (x : Point d) :
    |backward M s t f x| ≤ C * Real.exp (2 * (t-s)) := by
  have h := abs_backwardTerm_le_of_surface_unit M (surface_unit_of_model M) hs hst hb
  have hsum := (Real.summable_pow_div_factorial (2*(t-s))).mul_left C
  apply (tsum_of_norm_bounded (f := fun k => backwardTerm M t f k s x) hsum.hasSum
    (fun k => h k x)).trans_eq
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- A finite row prefix with an initial test and deterministic event-dependent birth tests.
The two summands are scaled by their respective powers of the population size. -/
theorem integral_initial_add_birth_sum_sq_le (M : Model d) (n k : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) (g : ℕ → Point d → ℝ)
    (hg : ∀ j, Measurable (g j)) {B : ℝ}
    (bf : ∀ x, |f x| ≤ B) (bg : ∀ j x, |g j x| ≤ B) :
    let D := M.toSamplerData
    (∫ ω, (Real.sqrt (population n) * (liveMean D n ω 0 f - ∫ x, f x ∂M.prior) +
      (∑ j ∈ Finset.range k, birthInnovation D n j (g j) ω) / Real.sqrt (population n))^2
      ∂runLaw D n) ≤ (1 + k / population n) * B^2 := by
  intro D
  let μ := runLaw D n
  let N := population n
  let a := Real.sqrt N
  have hN : 0 < N := by dsimp [N, population]; positivity
  have ha : 0 < a := Real.sqrt_pos.mpr hN
  have ha2 : a^2 = N := Real.sq_sqrt hN.le
  let m := ∫ x, f x ∂M.prior
  let L (X : Label n → Point d) := (∑ i, f (X i)) / N - m
  let S (ω : Noise D n) := ∑ j ∈ Finset.range k, birthInnovation D n j (g j) ω
  have hLm : Measurable L :=
    ((Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i)).div_const _).sub_const _
  have hL (X) : |L X| ≤ B + |m| := by
    unfold L
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => bf (X i))).trans_eq ?_)
    simp [Label, N, population, nsmul_eq_mul, mul_comm]
  have hL₂ : MemLp (fun ω : Noise D n => L ω.1) 2 μ := .of_bound
    (hLm.comp measurable_fst).aestronglyMeasurable _ (ae_of_all _ fun ω => hL ω.1)
  have hS₂ : MemLp S 2 μ := memLp_finsetSum _ fun j _ => MemLp.of_bound
    (integrable_birthInnovation D n j (g j) (hg j) ⟨B,bg j⟩).aestronglyMeasurable _
    (ae_of_all _ (abs_birthInnovation_le D n j (g j) (bg j)))
  have hcross : (∫ ω : Noise D n, L ω.1 * S ω ∂μ) = 0 := by
    simp only [S, Finset.mul_sum]
    rw [integral_finsetSum]
    · exact Finset.sum_eq_zero fun j _ =>
        integral_initial_mul_birthInnovation D n j hLm hL (hg j) ⟨B,bg j⟩
    · intro j _
      exact (integrable_birthInnovation D n j _ (hg j) ⟨B,bg j⟩).bdd_mul
        (hLm.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun ω => hL ω.1)
  have hf₂ : MemLp f 2 M.prior := .of_bound hf.aestronglyMeasurable B (ae_of_all _ bf)
  have hmean : (∫ ω, liveMean D n ω 0 f ∂μ) = m := by
    simpa [recordMean, D, μ, m] using integral_recordMean_zero M n hf bf
  have hvar : (∫ ω : Noise D n, (L ω.1)^2 ∂μ) = variance f M.prior / N := by
    have h := covariance_initial_liveMean D n hf₂ hf₂
    rw [covariance_self (measurable_liveMean D n 0 hf).aemeasurable,
      covariance_self hf.aemeasurable, variance_eq_integral (measurable_liveMean D n 0 hf).aemeasurable,
      hmean] at h
    exact h
  have hprior : variance f M.prior ≤ B^2 := by
    apply (variance_le_expectation_sq hf.aestronglyMeasurable).trans
    exact (integral_mono hf₂.integrable_sq (integrable_const (B^2)) (fun x => by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (bf x) 2)).trans_eq (by simp)
  have hbirth := integral_birthInnovation_sum_sq_le D n k g hg bg
  change (∫ ω, S ω ^ 2 ∂μ) ≤ k * B^2 at hbirth
  change (∫ ω : Noise D n, (a * L ω.1 + S ω / a)^2 ∂μ) ≤ _
  have he (ω : Noise D n) : (a * L ω.1 + S ω / a)^2 =
      N * L ω.1^2 + 2 * (L ω.1 * S ω) + S ω^2 / N := by
    rw [← ha2]
    field_simp
    ring
  simp_rw [he]
  have i₁ : Integrable (fun ω : Noise D n => N * L ω.1^2) μ := hL₂.integrable_sq.const_mul N
  have i₂ : Integrable (fun ω : Noise D n => 2 * (L ω.1 * S ω)) μ :=
    (hL₂.integrable_mul hS₂).const_mul 2
  have i₁₂ : Integrable (fun ω : Noise D n => N * L ω.1^2 + 2 * (L ω.1 * S ω)) μ := i₁.add i₂
  rw [integral_add i₁₂ (hS₂.integrable_sq.div_const N), integral_add i₁ i₂,
    integral_const_mul, integral_const_mul, integral_div, hcross, hvar]
  calc
    _ = variance f M.prior + (∫ ω, S ω ^ 2 ∂μ) / N := by field_simp; ring
    _ ≤ B^2 + k * B^2 / N := add_le_add hprior (div_le_div_of_nonneg_right hbirth hN.le)
    _ = _ := by dsimp [N]; ring

/-- G2T.52 under the original row law. Each completed birth uses its own
event time, and the bound is uniform in the row and the terminal time on [0,H]. -/
theorem integral_backwardNoise_sq_le (M : Model d) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) (n : ℕ) :
    (∫ ω, (backwardNoise M t f n ω)^2 ∂runLaw M.toSamplerData n) ≤
      (1+H) * Real.exp (4*H) * C^2 := by
  let N := population n
  have hN : 0 < N := by dsimp [N, population]; positivity
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  let B := C * Real.exp (2*H)
  have hmeas (s : ℝ) (hs : 0 ≤ s) : Measurable (backward M s t f) := by
    rcases le_total s t with h | h
    · exact (backwardRegular_of_model M t f hf ⟨C,hb⟩ s t hs h le_rfl).1
    · rwa [backward_eq_of_le M h]
  have hbound (s : ℝ) (hs : 0 ≤ s) (x) : |backward M s t f x| ≤ B := by
    rcases le_total s t with h | h
    · exact (abs_backward_le_exp M hs h hb x).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2])) hC)
    · rw [backward_eq_of_le M h]
      exact (hb x).trans (le_mul_of_one_le_right hC (Real.one_le_exp (by linarith [ht.1,ht.2])))
  let s (j : ℕ) := ((j+1 : ℕ) : ℝ) / N
  have hs (j) : 0 ≤ s j := div_nonneg (Nat.cast_nonneg _) hN.le
  have h := integral_initial_add_birth_sum_sq_le M n (completed n t) (hmeas 0 le_rfl)
    (fun j => backward M (s j) t f) (fun j => hmeas _ (hs j)) (hbound 0 le_rfl)
    (fun j => hbound _ (hs j))
  have hfloor : (completed n t : ℝ) ≤ N * t := Nat.floor_le (mul_nonneg hN.le ht.1)
  have hk : (completed n t : ℝ) / N ≤ H :=
    ((div_le_iff₀ hN).mpr (by simpa only [mul_comm t N] using hfloor)).trans ht.2
  apply h.trans ((mul_le_mul_of_nonneg_right (add_le_add_right hk 1) (sq_nonneg B)).trans_eq ?_)
  rw [show 4*H = 2*H + 2*H by ring, Real.exp_add]
  dsimp [B]
  ring

end NestedSampling
