module

public import ParticleTimeEnergyDefs
public import ParticleTimeRegionWindow
import ParticleAdaptiveOracle
import Mathlib.MeasureTheory.Integral.Pi

/-! # Comparing a late hit to the entire initial radius

On the remote event every initial label has superlevel volume above
exp(N). The largest squared radius, increased by one before squaring,
is bounded by the product of the corresponding factors over all labels.
Independence then gives a population power of a vanishing prior integral.
This absorbs any fixed factor exponential in N.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private def radiusFactor (n : ℕ) : Point d → ℝ :=
  {x | exp (population n) < timeVolume M x}.indicator (fun x => (1+‖x‖)^2)

private theorem radiusFactor_nonneg (n : ℕ) (x : Point d) : 0 ≤ radiusFactor M n x :=
  indicator_nonneg (fun _ _ => sq_nonneg _) x

private theorem radius_square_int : Integrable (fun x => (1+‖x‖)^2) M.prior := by
  have hi := ((integrable_const (μ := M.prior) (1:ℝ)).add (oraclePrior_secondMoment M)).const_mul 2
  refine hi.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change (1+‖x‖)^2 ≤ 2*(1+‖x‖^2)
  linarith only [sq_nonneg (1-‖x‖)]

private theorem radiusFactor_int (n : ℕ) : Integrable (radiusFactor M n) M.prior :=
  (radius_square_int M).indicator (measurableSet_lt measurable_const (measurable_timeVolume M))

private theorem radiusFactor_zero :
    Tendsto (fun n => ∫ x, radiusFactor M n x ∂M.prior) atTop (𝓝 0) := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have ht (x : Point d) : Tendsto (fun n => radiusFactor M n x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_exp_atTop.comp hN).eventually_ge_atTop (timeVolume M x)] with n hn
    exact (indicator_of_notMem (show x ∉ {x | exp (population n) < timeVolume M x}
      from hn.not_gt) _).symm
  have hb (n : ℕ) (x : Point d) : ‖radiusFactor M n x‖ ≤ (1+‖x‖)^2 := by
    rw [Real.norm_of_nonneg (radiusFactor_nonneg M n x)]
    unfold radiusFactor
    by_cases h : exp (population n) < timeVolume M x
    · simp [h]
    simp only [indicator_of_notMem (show x ∉
      {x | exp (population n) < timeVolume M x} from h)]
    exact sq_nonneg _
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence (μ := M.prior) (l := atTop)
      (F := radiusFactor M) (f := fun _ => 0) (fun x => (1+‖x‖)^2)
      (.of_forall fun n => (radiusFactor_int M n).aestronglyMeasurable)
      (.of_forall fun n => ae_of_all _ (hb n)) (radius_square_int M) (ae_of_all _ ht)

private theorem radiusFactor_prod (n : ℕ) (ω : Noise M.toSamplerData n)
    (hv : exp (population n) < bestVolume M n ω 0) :
    (1 + timeEnergyMax M (fun x => ‖x‖) n ω 0)^2 ≤ ∏ i, radiusFactor M n (ω.1 i) := by
  have he (i : Label n) : radiusFactor M n (ω.1 i) = (1+‖ω.1 i‖)^2 :=
    indicator_of_mem (show ω.1 i ∈ {x | exp (population n) < timeVolume M x} from
      hv.trans_le (bestVolume_le M n ω 0 i)) _
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ‖ω.1 i‖)
  change timeEnergyMax M (fun x => ‖x‖) n ω 0 = ‖ω.1 i‖ at hi
  rw [hi,← he]
  have h := Finset.prod_le_prod_of_subset_of_one_le₀ (f := fun a => radiusFactor M n (ω.1 a))
    (Finset.subset_univ ({i} : Finset (Label n))) (fun _ _ => radiusFactor_nonneg M n _)
    (fun a _ _ => by rw [he]; exact one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  simpa using h

/-- A general row variable with at most linear growth in the largest
initial radius, up to a fixed exponential in the population, has
vanishing second moment on the event of large initial volumes. -/
theorem time_radius_square_vanish (b : ℝ)
    (X : ∀ n, Noise M.toSamplerData n → ℝ) (A : ∀ n, Set (Noise M.toSamplerData n))
    (hi : ∀ n, MemLp (X n) 2 (runLaw M.toSamplerData n))
    (hm : ∀ n, MeasurableSet (A n))
    (hv : ∀ n, ∀ ω ∈ A n, exp (population n) < bestVolume M n ω 0)
    (hx : ∀ n, ∀ ω ∈ A n, |X n ω| ≤ exp (b * population n) *
      (1 + timeEnergyMax M (fun x => ‖x‖) n ω 0)) :
    Tendsto (fun n => ∫ ω, ((A n).indicator (X n) ω)^2 ∂runLaw M.toSamplerData n)
      atTop (𝓝 0) := by
  have ht := (radiusFactor_zero M).const_mul (exp (2*b))
  rw [mul_zero] at ht
  have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp (tendsto_add_atTop_nat 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => integral_nonneg fun _ => sq_nonneg _) ?_
  filter_upwards [ht.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with n hn
  let f := radiusFactor M n
  let Y (ω : Noise M.toSamplerData n) := ∏ i, f (ω.1 i)
  have hy : Integrable Y (runLaw M.toSamplerData n) := by
    have hp : Integrable (fun X : Label n → Point d => ∏ i, f (X i))
        (Measure.pi fun _ : Label n => M.prior) :=
      Integrable.fintype_prod (f := fun _ => f) (fun _ => radiusFactor_int M n)
    exact hp.comp_fst (Measure.infinitePi fun _ : ℕ => eventLaw M.toSamplerData n)
  have he : (∫ ω, Y ω ∂runLaw M.toSamplerData n) = (∫ x, f x ∂M.prior)^(n+2) := by
    change (∫ ω, (fun X : Label n → Point d => ∏ i, f (X i)) ω.1 ∂
      (Measure.pi fun _ : Label n => M.prior).prod
        (Measure.infinitePi fun _ : ℕ => eventLaw M.toSamplerData n)) = _
    rw [integral_fun_fst (fun X : Label n → Point d => ∏ i, f (X i))]
    simpa [Label] using (integral_fintype_prod_eq_pow (ι := Label n) (μ := M.prior) f)
  refine (integral_mono ((hi n).indicator (hm n).nullMeasurableSet).integrable_sq
    (hy.const_mul (exp (b * population n)^2)) ?_).trans ?_
  · intro ω
    change ((A n).indicator (X n) ω)^2 ≤ exp (b * population n)^2 * Y ω
    by_cases ha : ω ∈ A n
    · rw [indicator_of_mem ha,← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) (hx n ω ha) 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (radiusFactor_prod M n ω (hv n ω ha)) (sq_nonneg _)
    rw [indicator_of_notMem ha,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => radiusFactor_nonneg M n _)
  · have heq : exp (b * population n)^2 = exp (2*b)^(n+2) := by
      rw [← exp_nat_mul,← exp_nat_mul]
      congr 1
      simp only [population,Nat.cast_add,Nat.cast_ofNat]
      ring
    rw [integral_const_mul,he,heq,← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (exp_pos _).le
      (integral_nonneg (fun _ => radiusFactor_nonneg M n _))) hn _

/-- On the remote window the part of the squared error bounded using
the initial radius vanishes for every fixed exponential factor. -/
theorem time_energy_radius_vanish {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (t : ℕ → ℝ) (p a C b : ℝ) :
    Tendsto (fun n => ∫ ω, (((timeRemoteWindow M δ t a C n ∩
      {w | |(population n)^p * (t n - firstHitTime M (δ n) n w)| ≤
        exp (b * population n)*(1 + timeEnergyMax M (fun x => ‖x‖) n w 0)}).indicator
      (fun w => (population n)^p * (t n - firstHitTime M (δ n) n w))) ω)^2
      ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  refine time_radius_square_vanish M b _ _ ?_ ?_ (fun _ _ h => h.1.2.1) (fun _ _ h => h.2)
  · intro n
    have hi : MemLp (firstHitTime M (δ n) n) 2 (runLaw M.toSamplerData n) := by
      simpa using firstHitTime_memLp M (hδ n) n 2
    exact ((memLp_const (t n)).sub hi).const_mul _
  · intro n
    have hy := (measurable_timeEnergyMax M (E := fun x => ‖x‖) measurable_norm n 0).mono
      ((completedFiltration M.toSamplerData n).le 0) le_rfl
    exact (measurable_timeRemoteWindow M δ t a C n).inter (measurableSet_le
      (continuous_abs.measurable.comp (((measurable_firstHitTime M (δ n) n).const_sub _).const_mul _))
      ((hy.const_add _).const_mul _))

end ParticleReview.Shrinking
