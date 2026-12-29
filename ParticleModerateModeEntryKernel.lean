module

public import ParticleLateRareMinor
import all ParticleLateRareMinor
import all ParticleScaleMinorization
import all CutoffCellIteration
import AngularTrace
import FluidUniqueness

/-! # A Gaussian entrance bound for arbitrary Borel subsets

The proposal floor on the compact peak region applies to each
destination in the target. At every seed, including seeds tied with
the threshold, the lower bound only depends on the target's prior volume.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

theorem mode_indicator_bound (A : Set (Point d)) (x : Point d) :
    |A.indicator (fun _ => (1:ℝ)) x| ≤ 1 := by
  by_cases h : x ∈ A <;> simp [h]

private theorem mode_attempt_lower (M : Model d) :
    ∃ c : ℝ, 0 < c ∧ ∀ {A : Set (Point d)}, MeasurableSet A → ∀ {q : ℝ},
      (∀ y ∈ A, M.mass y < q) → q < r 1 → ∀ x, M.mass x ≤ q →
      c*M.prior.real A ≤ attemptTest M q (A.indicator (fun _ => 1)) x := by
  obtain ⟨c,hc,h⟩ := peak_kernel_floor M
  refine ⟨c,hc,?_⟩
  intro A hA q haq hq x hx
  let D := M.toSamplerData
  let g := A.indicator (fun _ => (1:ℝ))
  have hg : Measurable g := measurable_const.indicator hA
  have hn (y) : 0 ≤ g y := indicator_nonneg (fun _ _ => zero_le_one) _
  have hi := integrable_payoff_at_seed M q hg (mode_indicator_bound A) x
  have hfin := ae_of_all (volume : Measure (Point d)) fun z =>
    (show ENNReal.ofReal (D.proposalDensity z) < ⊤ from ENNReal.ofReal_lt_top)
  have hm := D.measurable_proposalDensity.ennreal_ofReal
  have hh : M.proposal = _ := D.proposal_eq_withDensity
  rw [attemptTest_eq_integral,hh,integral_withDensity_eq_integral_toReal_smul hm hfin]
  rw [hh,integrable_withDensity_iff_integrable_smul' hm hfin] at hi
  have he : c*M.prior.real A = ∫ z, c * (M.p (x+z) * g (x+z)) := by
    rw [integral_const_mul,translated_prior M x g,show (∫ y, g y ∂M.prior) = M.prior.real A
      from integral_indicator_one hA]
  rw [he]
  apply integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg hc.le
    (mul_nonneg (M.p_pos _).le (hn _))) hi
  refine ae_of_all _ fun z => ?_
  change _ ≤ (ENNReal.ofReal (D.proposalDensity z)).toReal • attemptPayoff M q g (x,z)
  rw [ENNReal.toReal_ofReal (density_pos ..).le,smul_eq_mul,attemptPayoff]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr (massAcceptance_mem_Icc ..).2) (hn _)))
    (density_pos ..).le)
  change c * (M.p (x+z) * g (x+z)) ≤ D.proposalDensity z * (massAcceptance M q x (x+z) * g (x+z))
  rw [← mul_assoc,← mul_assoc]
  by_cases hy : x+z ∈ A
  · apply mul_le_mul_of_nonneg_right _ (hn _)
    have hu := h x (x+z) (hx.trans_lt hq) ((haq _ hy).trans hq)
    rw [add_sub_cancel_left] at hu
    rw [massAcceptance,ite_eq_left (haq _ hy)]
    rcases le_total (M.p x) (M.p (x+z)) with hp|hp
    · rw [max_eq_right hp] at hu
      rwa [min_eq_left ((one_le_div (M.p_pos _)).mpr hp),mul_one]
    rw [max_eq_left hp] at hu
    rw [min_eq_right ((div_le_one (M.p_pos _)).mpr hp),← mul_div_assoc,
      le_div_iff₀ (M.p_pos _),mul_right_comm]
    exact mul_le_mul_of_nonneg_right hu (M.p_pos _).le
  · rw [show g (x+z) = 0 from indicator_of_notMem hy _,mul_zero,mul_zero]

theorem gaussian_mode_minor (M : Model d) :
    ∃ c : ℝ, 0 < c ∧ ∀ {A : Set (Point d)}, MeasurableSet A → ∀ {q : ℝ},
      (∀ y ∈ A, M.mass y < q) → q < r 1 → ∀ x, M.mass x ≤ q →
      c*M.prior.real A ≤ replacementTest M q (A.indicator (fun _ => 1)) x := by
  obtain ⟨c,hc,h⟩ := mode_attempt_lower M
  refine ⟨c,hc,?_⟩
  intro A hA q haq hq
  suffices ∀ j : ℕ, 0 < j → ∀ x, M.mass x ≤ q →
      c*M.prior.real A ≤ (attemptTest M q)^[j] (A.indicator (fun _ => 1)) x from this M.T M.T_pos
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj x hx
    by_cases hj' : j = 0
    · subst j
      simpa using h hA haq hq x hx
    let f := (attemptTest M q)^[j] (A.indicator (fun _ => 1))
    have hf : Measurable f := measurable_iterate_attemptTest M q j (measurable_const.indicator hA)
    have bf : ∀ x, |f x| ≤ 1 := abs_iterate_attemptTest_le M q j (mode_indicator_bound A)
    have hh := ih (Nat.pos_of_ne_zero hj')
    rw [Function.iterate_succ_apply',attemptTest_eq_integral]
    have hi := integrable_payoff_at_seed M q hf bf x
    apply le_trans (b := ∫ _z, c*M.prior.real A ∂M.proposal) (by simp)
    apply integral_mono (integrable_const _) hi
    intro z
    have hxx : c*M.prior.real A ≤ f x := hh _ hx
    by_cases hy : M.mass (x+z) < q
    · obtain ⟨hu,hv⟩ := massAcceptance_mem_Icc M q x (x+z)
      have hyy : c*M.prior.real A ≤ f (x+z) := hh _ hy.le
      change c*M.prior.real A ≤ attemptPayoff M q f (x,z)
      unfold attemptPayoff
      linarith only [mul_le_mul_of_nonneg_left hyy hu,
        mul_le_mul_of_nonneg_left hxx (sub_nonneg.mpr hv)]
    · simpa only [attemptPayoff,massAcceptance,ite_eq_right hy,zero_mul,sub_zero,one_mul,
        zero_add] using hxx

end ParticleReview.Shrinking
