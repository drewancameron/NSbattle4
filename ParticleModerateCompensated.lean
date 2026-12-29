module

public import ParticleModerateArray

/-! # The compensated log moment generating function is negligible at speed h² -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real NestedSampling
namespace ParticleReview.Moderate

variable {d : ℕ} {h : ℕ → ℝ} {g : Point d → ℝ} {F : ℕ → ℕ → Point d → ℝ}

theorem compensated_rows (D : SamplerData d) (hh : Scale h) {C B t : ℝ} (ht : 0 ≤ t)
    (hg : Measurable g) (bg : ∀ x, |g x| ≤ C) (hb : 2*C ≤ B)
    (hv : |priorCov D g| ≤ B) (hc : C*C+C*C ≤ B)
    (hf : ∀ n j, j < completed n t → Measurable (F n j))
    (bf : ∀ n j, j < completed n t → ∀ x, |F n j x| ≤ C) :
    Compensated (runLaw D) h (fun n => rowSource D n g (F n) (completed n t))
      (fun n => rowBracket D n g (F n) (completed n t)) := by
  intro θ ε he
  let δ := ε/((1+t)*(θ^2+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hB := (abs_nonneg _).trans hv
  have hs : Tendsto (fun n => θ*(h n / sqrt (population n))) atTop (𝓝 0) := by
    simpa using hh.small.const_mul θ
  filter_upwards [hs.eventually (sandwich_eventually hB hd)] with n hn
  let k := completed n t
  let N := population n
  let u := θ*(h n / sqrt N)
  have hN : 0 < N := by unfold N population; positivity
  have hk : (k:ℝ) ≤ N*t := Nat.floor_le (mul_nonneg hN.le ht)
  have he' : (N+k) * (δ*u^2) ≤ ε*h n^2 := by
    refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl hk) (by positivity : 0 ≤ δ*u^2)).trans ?_
    have h1 : (N+N*t) * (δ*u^2) = (1+t)*θ^2*δ*h n^2 := by
      unfold u
      rw [mul_pow,div_pow,Real.sq_sqrt hN.le]
      field_simp
    rw [h1]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith : θ^2 ≤ θ^2+1) (by positivity : 0 ≤ 1+t)) hd.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  have hhrow := tilt_integral D n hn hg bg hb hv hc k (hf n) (bf n)
  have hfun : tilt D n g (F n) (θ*(h n / sqrt (population n))) k =
      fun ω => exp (θ*h n*rowSource D n g (F n) k ω -
        θ^2/2*h n^2*rowBracket D n g (F n) k ω) := funext (tilt_eq D n g (F n) k θ (h n))
  rw [hfun] at hhrow
  refine ⟨hhrow.2.1, le_trans (exp_le_exp.mpr ?_) hhrow.2.2.1, hhrow.2.2.2.trans (exp_le_exp.mpr he')⟩
  change -ε*h n^2 ≤ (N+k) * (-δ*u^2)
  linarith only [he']

end ParticleReview.Moderate
