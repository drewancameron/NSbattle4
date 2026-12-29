module

public import CutoffCellIteration
import all ParticleE2Volume

/-! # Uniform cutoff sensitivity of the Gaussian replacement near zero

Below mass exp(-1) the prior density has a positive lower bound.
The half-open strip between two cutoffs then has uniformly small
translated proposal probability. The argument is pointwise at the
seed, including seeds on either boundary. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

private theorem late_cell (M : Model d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l u : ℝ}, l ≤ u → u ≤ r 1 → ∀ x,
      |massCellAcceptance M l u x| ≤ C * (u - l) := by
  obtain ⟨c,hc,hp⟩ := rare_density_lower M
  let Q := (M.toSamplerData.proposalDensityBound : ℝ)
  have hQ : 0 ≤ Q := NNReal.coe_nonneg _
  refine ⟨Q / c,by positivity,?_⟩
  intro l u hlu hu x
  let S := M.mass ⁻¹' Ico l u
  let f : Point d → ℝ := S.indicator 1
  have hS : MeasurableSet S := M.measurable_mass measurableSet_Ico
  have hf : Measurable f := measurable_one.indicator hS
  have hpos : 0 ≤ f := indicator_nonneg (fun _ _ => zero_le_one)
  have hπ : (∫ y, S.indicator M.p y) ≤ u-l := by
    have he : (∫ y, S.indicator M.p y) = M.prior.real S := by
      rw [integral_indicator hS]
      change _ = (volume.withDensity (fun y => ENNReal.ofReal (M.p y))).real S
      rw [withDensity_real_apply _ hS, integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun y => (M.p_pos y).le) M.p_smooth.continuous.aestronglyMeasurable]
    rw [he]
    unfold S
    rw [← map_measureReal_apply M.measurable_mass measurableSet_Ico,M.map_mass,
      measureReal_restrict_apply measurableSet_Ico]
    apply (measureReal_mono inter_subset_left (by simp)).trans
    simp [Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr hlu)]
  have hi := (M.integrable_priorDensity.indicator hS).const_mul (1 / c)
  have hle (y) : f y ≤ 1 / c * S.indicator M.p y := by
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
      change S.indicator 1 y ≤ _
      rw [indicator_of_mem hy, Pi.one_apply,one_div,le_inv_mul_iff₀ hc,mul_one]
      exact hp y (lt_of_lt_of_le hy.2 hu)
    · simp [f,hy]
  have hfi : Integrable f volume := hi.mono' hf.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (hpos y)]; exact hle y)
  have hi' : Integrable (fun e => f (x+e)) M.proposal :=
    .of_bound (hf.comp (measurable_const.add measurable_id)).aestronglyMeasurable 1
      (ae_of_all _ fun e => by by_cases h : x+e ∈ S <;> simp [f,h])
  have hacc (e) : massCellPayoff M l u (x,e) ∈ Icc 0 (f (x+e)) := by
    by_cases h : M.mass (x+e) ∈ Ico l u
    · simpa [massCellPayoff,f,S,h] using massAcceptance_mem_Icc M 1 x (x+e)
    · simp [massCellPayoff,f,S,h]
  rw [abs_of_nonneg ((massCellAcceptance_properties M l u).2 x).1]
  calc
    _ ≤ ∫ e, f (x+e) ∂M.proposal :=
      integral_mono_of_nonneg (ae_of_all _ fun e => (hacc e).1) hi'
        (ae_of_all _ fun e => (hacc e).2)
    _ ≤ Q * ∫ y, f y := M.toSamplerData.integral_translated_proposal_le hf hpos hfi x
    _ ≤ Q * ∫ y, 1 / c * S.indicator M.p y :=
      mul_le_mul_of_nonneg_left (integral_mono hfi hi hle) hQ
    _ ≤ _ := by
      rw [integral_const_mul,← mul_assoc,← div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hπ (by positivity)

/-- A common Lipschitz constant in the rare cutoff, uniform over all
seeds and measurable tests of unit envelope. -/
theorem late_kernel (M : Model d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ}, a ∈ Icc 0 (r 1) → b ∈ Icc 0 (r 1) →
      ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) → ∀ x,
        |replacementTest M a f x - replacementTest M b f x| ≤ C * |a-b| := by
  obtain ⟨D,hD,hd⟩ := late_cell M
  let K := 2 * (∑ i ∈ Finset.range M.T, (2:ℝ)^i) * D
  refine ⟨K+1,by unfold K; positivity,?_⟩
  intro a b ha hb f hf bf x
  let l := min a b
  let u := max a b
  have hlu : l ≤ u := (min_le_left a b).trans (le_max_left a b)
  have hu : u ≤ r 1 := max_le ha.2 hb.2
  have he : u-l = |a-b| := by
    rcases le_total a b with h|h
    · simp [u,l,max_eq_right h,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    · simp [u,l,max_eq_left h,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
  obtain ⟨hm,hn⟩ := massCellAcceptance_properties M l u
  refine (abs_replacementTest_sub_le_massCellSum M (a := a) (b := b)
    (l := l) (u := u) ⟨min_le_left ..,le_max_left ..⟩ ⟨min_le_right ..,le_max_right ..⟩
    hf bf x).trans ?_
  have h (i : ℕ) := (le_abs_self _).trans ((iterate_attemptEnvelope_properties M i hm
    (fun y => (hn y).1) (hd hlu hu)).2.2 x)
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.range M.T) (fun i _ => h i))
    (by norm_num : (0:ℝ) ≤ 2 * 1)).trans
  rw [← Finset.sum_mul,he,mul_one,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)

/-- At the strict zero cutoff every proposal is rejected. -/
theorem late_kernel_zero (M : Model d) (f : Point d → ℝ) : replacementTest M 0 f = f := by
  apply Function.iterate_fixed
  funext x
  have hn (y) : ¬M.mass y < 0 := ENNReal.toReal_nonneg.not_gt
  simp [attemptTest,hn]

end ParticleReview.Shrinking
