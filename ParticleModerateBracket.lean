module

public import ParticleModerateBracketCell
import all BorelBirthBracket

/-! # Exponential concentration of the completed birth bracket -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Moderate
variable {d : ℕ} {H ε : ℝ}

/-- Uniformly through the terminal time, conditional covariance tested
at the completed right endpoints tracks integrated fluid covariance
outside an event of exponentially small probability. -/
theorem bracket (M : Model d) (hH : 0 ≤ H) (f g : ℝ → Point d → ℝ)
    (hf : ∀ s ∈ Icc 0 H, Measurable (f s)) (hg : ∀ s ∈ Icc 0 H, Measurable (g s))
    {B : ℝ} (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B)
    (bg : ∀ s ∈ Icc 0 H, ∀ x, |g s x| ≤ B)
    (uf : UniformTimeTest H f) (ug : UniformTimeTest H g) (hε : 0 < ε) :
    ∀ᶠ z in exponentialRows M, ∀ t : ClockInterval H,
      |(∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) (f s) (g s)) -
        (∑ k ∈ Finset.range (completed z.1 t), birthPredictableCov M.toSamplerData z.1 k
          (f ((k+1 : ℕ) / population z.1)) (g ((k+1 : ℕ) / population z.1)) z.2) /
            population z.1| < ε := by
  let η := (ε/2)/(H+1)
  have hη : 0 < η := by unfold η; positivity
  have hv := (borelTimeCovariance_cellLLN M hH f g hf hg bf bg uf ug).1
  filter_upwards [covariance_cell M hH f g hf hg bf bg uf ug hη,
    ((population_atTop M).const_div_atTop (B*B+B*B)).eventually_lt_const (half_pos hε)]
    with z hz hn
  intro t
  let N := population z.1
  have hN : 0 < N := by unfold N population; positivity
  let u (k : ℕ) := min H (((k+1:ℕ):ℝ)/N)
  have hu (k) : u k ∈ Icc 0 H := ⟨le_min hH (by positivity),min_le_left ..⟩
  let P (k : ℕ) := birthPredictableCov M.toSamplerData z.1 k (f (u k)) (g (u k)) z.2
  have hb (k) : |P k| ≤ B*B+B*B := abs_cov_borel_le _ _ _ _ _ _ (bf _ (hu k)) (bg _ (hu k))
  have he (k) (hk : k ∈ Finset.range (completed z.1 t)) : P k =
      birthPredictableCov M.toSamplerData z.1 k (f ((k+1:ℕ)/N)) (g ((k+1:ℕ)/N)) z.2 := by
    have hk' : (((k+1:ℕ):ℝ)/N) ≤ H := (div_le_iff₀' hN).mpr
      ((Nat.cast_le.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).trans
        ((Nat.floor_le (mul_nonneg hN.le t.2.1)).trans (mul_le_mul_of_nonneg_left t.2.2 hN.le)))
    simp only [P,u,min_eq_right hk']
  have h := abs_integral_sub_completed_sum_le z.1 P hb hη.le hv hz t
  rw [Finset.sum_congr rfl he] at h
  have hh : η*H ≤ ε/2 := (mul_le_mul_of_nonneg_left (by linarith : H ≤ H+1) hη.le).trans_eq
    (div_mul_cancel₀ _ (by positivity))
  exact h.trans_lt ((add_lt_add_of_le_of_lt hh hn).trans_eq (add_halves ε))

/-- Exponential concentration of the actual conditional variance sum
for a backward test. The initial variance is removed because the sum
starts at the first birth. -/
theorem backward_bracket_exponential (M : Model d) {t : ℝ} (ht : 0 ≤ t)
    (f : Point d → ℝ) (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (hε : 0 < ε) :
    let D := M.toSamplerData
    let init := testCov (fun h => ∫ x, h x ∂M.prior) (backward M 0 t f) (backward M 0 t f)
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, (runLaw D n).real {ω |
      ε ≤ |xiCov M t f t f - init -
        (∑ k ∈ Finset.range (completed n t), birthPredictableCov D n k
          (backward M ((k+1 : ℕ) / population n) t f)
          (backward M ((k+1 : ℕ) / population n) t f) ω) / population n|} ≤
        Real.exp (-c * population n) := by
  obtain ⟨m,hm⟩ := M.minimum_zero
  obtain ⟨mg,⟨B,bg⟩,ug⟩ := backward_testCurve M hm
    (fun a g _ _ => M.tau_eq_massAngularTrace hm a g) ht le_rfl f hf bf
  have hs := bracket M ht (fun s => backward M s t f) (fun s => backward M s t f)
    mg mg bg bg ug ug hε
  have h := exponentialRows_bound (hs.mono fun _ h => h ⟨t,ht,le_rfl⟩)
  simpa only [not_lt,xiCov,add_sub_cancel_left,min_self,intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo] using h

end ParticleReview.Moderate
