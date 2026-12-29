module

public import ParticleAdaptiveReportTransfer
public import Mathlib.Probability.Moments.Covariance

/-! # Bias and actual covariance of finite report vectors on their original scales -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview
variable {d a : ℕ}

structure ReportScale (M : Model d) (V : (n : ℕ) → Noise M.toSamplerData n → Fin a → ℝ)
    (m : Fin a → ℝ) (K : Fin a → Fin a → ℝ) : Prop where
  memLp : ∀ i n, MemLp (fun ω => V n ω i) 2 (runLaw M.toSamplerData n)
  bias : ∀ i, Tendsto (fun n => Real.sqrt (population n) *
    ((∫ ω, V n ω i ∂runLaw M.toSamplerData n) - m i)) atTop (𝓝 0)
  covariance : ∀ i j, Tendsto (fun n => population n *
    ProbabilityTheory.covariance (fun ω => V n ω i) (fun ω => V n ω j)
      (runLaw M.toSamplerData n)) atTop (𝓝 (K i j))

/-- The repeated coordinate in the mixed moment bound gives square integrability
on every row. The product of the scaled biases vanishes in the covariance. -/
theorem reportScale_of_moments {M : Model d} {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    (V : (n : ℕ) → Noise M.toSamplerData n → Fin a → ℝ) (m : Fin a → ℝ)
    (Z : Ω → Fin a → ℝ) (K : Fin a → Fin a → ℝ)
    (hm : ReportMoments M (fun n ω i => Real.sqrt (population n) * (V n ω i - m i)) Z Q)
    (hz : ∀ i, (∫ w, Z w i ∂Q) = 0)
    (hk : ∀ i j, (∫ w, Z w i * Z w j ∂Q) = K i j) :
    ReportScale M V m K := by
  let Y := fun n ω i => Real.sqrt (population n) * (V n ω i - m i)
  have hY (i : Fin a) (n : ℕ) : MemLp (fun ω => Y n ω i) 2 (runLaw M.toSamplerData n) := by
    have h1 : Integrable (fun ω => Y n ω i) (runLaw M.toSamplerData n) := by
      simpa [Y] using (hm.mixed 1 (fun _ => i)).1 n
    apply (memLp_two_iff_integrable_sq h1.aestronglyMeasurable).mpr
    simpa [Y] using (hm.mixed 2 (fun _ => i)).1 n
  have hV (i : Fin a) (n : ℕ) : MemLp (fun ω => V n ω i) 2 (runLaw M.toSamplerData n) := by
    have hN : 0 < population n := by unfold population; positivity
    convert ((hY i n).const_mul (Real.sqrt (population n))⁻¹).add (memLp_const (m i)) using 1
    funext ω
    simp [Pi.add_apply,Y,(Real.sqrt_pos.mpr hN).ne']
  refine ⟨hV, fun i => ?_, fun i j => ?_⟩
  · have h := hm.mean i
    rw [hz] at h
    apply h.congr'
    filter_upwards with n
    rw [integral_const_mul, integral_sub ((hV i n).integrable (by norm_num)) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  · have h := (hm.second i j).sub ((hm.mean i).mul (hm.mean j))
    rw [hk,hz,hz,zero_mul,sub_zero] at h
    apply h.congr'
    filter_upwards with n
    have hN : 0 ≤ population n := by unfold population; positivity
    have he := covariance_eq_sub (hY i n) (hY j n)
    simp only [Pi.mul_apply] at he
    simpa only [Y, covariance_const_mul_left, covariance_const_mul_right,
      covariance_sub_const_left ((hV i n).integrable (by norm_num)),
      covariance_sub_const_right ((hV j n).integrable (by norm_num)),
      ← mul_assoc, Real.mul_self_sqrt hN] using he.symm

end ParticleReview
