module

public import ParticleLateRareSurvival
import all ParticleE2Volume
import MetropolisBirth

/-! # An upper bound for entering a Borel subset near the peak

On the compact region containing the peak cut, a positive lower bound on
the prior density converts the spatial envelope into a bound proportional
to the prior mass. The bound applies at every seed and cutoff. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

theorem gaussian_mode_kernel :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Set (Point d), MeasurableSet A →
      (∀ y ∈ A, M.mass y < r 1) → ∀ q x,
      replacementTest M q (A.indicator (fun _ => (1:ℝ))) x ≤
        A.indicator (fun _ => (1:ℝ)) x + C * M.prior.real A := by
  obtain ⟨c,hc,hp⟩ := rare_density_lower M
  have hD := replacementSpatialConstant_nonneg M
  refine ⟨replacementSpatialConstant M / c + 1,by positivity,?_⟩
  intro A hA hs q x
  let f := A.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hA
  have h0 : 0 ≤ f := fun _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have bf (y) : |f y| ≤ 1 := by
    by_cases hy : y ∈ A <;> simp [f,hy]
  have hπ : (∫ y, A.indicator M.p y) = M.prior.real A := by
    rw [integral_indicator hA]
    change _ = (volume.withDensity (fun y => ENNReal.ofReal (M.p y))).real A
    rw [withDensity_real_apply _ hA, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun y => (M.p_pos y).le) M.p_smooth.continuous.aestronglyMeasurable]
  have hi := (M.integrable_priorDensity.indicator hA).const_mul (1 / c)
  have hle (y) : f y ≤ 1 / c * A.indicator M.p y := by
    by_cases hy : y ∈ A
    · simp only [f,indicator_of_mem hy,one_div,inv_mul_eq_div]
      exact (one_le_div hc).mpr (hp y (hs y hy))
    · simp [f,hy]
  have hfi : Integrable f volume := hi.mono' hf.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (h0 y)]; exact hle y)
  apply (replacementTest_le_spatialEnvelope M q hf h0 bf hfi x).trans
  apply add_le_add_right
  apply (mul_le_mul_of_nonneg_left (integral_mono hfi hi hle) hD).trans
  rw [integral_const_mul,hπ,← mul_assoc,mul_one_div]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) measureReal_nonneg

theorem gaussian_mode_prediction :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Set (Point d), MeasurableSet A →
      (∀ y ∈ A, M.mass y < r 1) → ∀ {n : ℕ} (X : Label n → Point d) (o : OrderCode n),
      (∀ i, X i ∉ A) →
      survivorBirthMean M.toSamplerData X o (A.indicator (fun _ => (1:ℝ))) ≤ C * M.prior.real A := by
  obtain ⟨C,hC,h⟩ := gaussian_mode_kernel M
  refine ⟨C,hC,?_⟩
  intro A hA hs n X o hx
  let f := A.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hA
  have bf (y) : |f y| ≤ 1 := by
    by_cases hy : y ∈ A <;> simp [f,hy]
  let i := victim M.toSamplerData X o
  have hw (j : Label n) :
      walkTest M.toSamplerData (M.likelihood (X i)) f (X j) ≤ C * M.prior.real A := by
    rw [walkTest_eq_replacementTest M M.likelihood_lt_iff_mass_lt _ _ hf bf]
    simpa only [indicator_of_notMem (hx j),zero_add] using h A hA hs (M.mass (X i)) (X j)
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
  exact (Finset.sum_le_sum (s := Finset.univ) fun (j : Fin (n+1)) _ =>
    hw (i.succAbove j)).trans_eq (by simp [mul_comm])

end ParticleReview.Shrinking
