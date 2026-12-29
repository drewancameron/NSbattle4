module

public import ParticleLateRareMinor
import all ParticleLateRareMinor
import all CutoffCellIteration
import FluidUniqueness
import AngularTrace

/-! # Gaussian entry from any strict compact cut

A version of the peak minorization valid up to an arbitrary fixed upper
rank below one. The lower bound may depend on this outer cutoff.
The original Gaussian attempts are used also at tied seeds. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling ParticleReview.Shrinking
namespace ParticleReview.Moderate
variable {d : ℕ}

private theorem compact_kernel_floor (M : Model d) {u : ℝ} (h : u ∈ Ioo (0 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y, M.mass x < u → M.mass y < u →
      c * max (M.p x) (M.p y) ≤ M.toSamplerData.proposalDensity (y-x) := by
  let v := M.energyMassIso.symm ⟨u,h⟩
  have he : M.sublevelCDF v = u :=
    (M.energyMassIso_apply v).symm.trans (congrArg Subtype.val (M.energyMassIso.apply_symm_apply _))
  obtain ⟨K,hK,hsub⟩ := Filter.mem_cocompact.mp
    (M.tendsto_potential_cocompact (Ici_mem_atTop (v:ℝ)))
  have hin (y) (hy : M.mass y < u) : y ∈ K := by
    by_contra hn
    exact hy.not_ge (he.symm.le.trans
      (M.monotone_sublevelCDF (show (v:ℝ) ≤ M.V y from hsub hn)))
  obtain ⟨m,hm⟩ := M.minimum_zero
  have hne : K.Nonempty := ⟨m,hin m (((M.mass_eq_zero_iff m).mpr hm).trans_lt h.1)⟩
  obtain ⟨c,hc,hc'⟩ := compact_floor M.p M.toSamplerData.proposalDensity
    M.p_smooth.continuous M.toSamplerData.continuous_proposalDensity M.p_pos
    (density_pos _) hK hne
  exact ⟨c,hc,fun x y hx hy => hc' x y (hin x hx) (hin y hy)⟩

private theorem compact_attempt_lower (M : Model d) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {a q : ℝ}, 0 < a → a ≤ q → q < u → ∀ x, M.mass x ≤ q →
      c*a ≤ attemptTest M q (rankMark M a) x := by
  obtain ⟨c,hc,h⟩ := compact_kernel_floor M hu
  refine ⟨c,hc,?_⟩
  intro a q ha haq hq x hx
  let D := M.toSamplerData
  let g := rankMark M a
  have hi := integrable_payoff_at_seed M q (rankMark_measurable M a) (rankMark_bound M a) x
  have hfin := ae_of_all (volume : Measure (Point d)) fun z =>
    (show ENNReal.ofReal (D.proposalDensity z) < ⊤ from ENNReal.ofReal_lt_top)
  have hm := D.measurable_proposalDensity.ennreal_ofReal
  have hh : M.proposal = _ := D.proposal_eq_withDensity
  rw [attemptTest_eq_integral,hh,integral_withDensity_eq_integral_toReal_smul hm hfin]
  rw [hh,integrable_withDensity_iff_integrable_smul' hm hfin] at hi
  have ha' : a ∈ Icc (0:ℝ) 1 :=
    ⟨ha.le,haq.trans (hq.le.trans hu.2.le)⟩
  have he : c*a = ∫ z, c * (M.p (x+z) * g (x+z)) := by
    rw [integral_const_mul,translated_prior M x g,integral_rankMark M ha']
  rw [he]
  apply integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg hc.le
    (mul_nonneg (M.p_pos _).le (rankMark_nonneg ..))) hi
  refine ae_of_all _ fun z => ?_
  change _ ≤ (ENNReal.ofReal (D.proposalDensity z)).toReal • attemptPayoff M q g (x,z)
  rw [ENNReal.toReal_ofReal (density_pos ..).le,smul_eq_mul,attemptPayoff]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr (massAcceptance_mem_Icc ..).2) (rankMark_nonneg ..)))
    (density_pos ..).le)
  change c * (M.p (x+z) * g (x+z)) ≤ D.proposalDensity z * (massAcceptance M q x (x+z) * g (x+z))
  rw [← mul_assoc,← mul_assoc]
  by_cases hy : M.mass (x+z) < a
  · apply mul_le_mul_of_nonneg_right _ (rankMark_nonneg ..)
    have hu := h x (x+z) (hx.trans_lt hq) ((hy.trans_le haq).trans hq)
    rw [add_sub_cancel_left] at hu
    rw [massAcceptance,ite_eq_left (hy.trans_le haq)]
    rcases le_total (M.p x) (M.p (x+z)) with hp|hp
    · rw [max_eq_right hp] at hu
      rwa [min_eq_left ((one_le_div (M.p_pos _)).mpr hp),mul_one]
    rw [max_eq_left hp] at hu
    rw [min_eq_right ((div_le_one (M.p_pos _)).mpr hp),← mul_div_assoc,
      le_div_iff₀ (M.p_pos _),mul_right_comm]
    exact mul_le_mul_of_nonneg_right hu (M.p_pos _).le
  · rw [show g (x+z) = 0 from ite_eq_right hy,mul_zero,mul_zero]

theorem gaussian_rank_minor_at (M : Model d) {u : ℝ} (hu₀ : u ∈ Ioo (0 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {a q : ℝ}, 0 < a → a ≤ q → q < u → ∀ x, M.mass x ≤ q →
      c*a ≤ replacementTest M q (rankMark M a) x := by
  obtain ⟨c,hc,h⟩ := compact_attempt_lower M hu₀
  refine ⟨c,hc,?_⟩
  intro a q ha haq hq
  suffices ∀ j : ℕ, 0 < j → ∀ x, M.mass x ≤ q →
      c*a ≤ (attemptTest M q)^[j] (rankMark M a) x from this M.T M.T_pos
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj x hx
    by_cases hj' : j = 0
    · subst j
      simpa using h ha haq hq x hx
    let f := (attemptTest M q)^[j] (rankMark M a)
    have hf : Measurable f := measurable_iterate_attemptTest M q j (rankMark_measurable M a)
    have bf : ∀ x, |f x| ≤ 1 := abs_iterate_attemptTest_le M q j (rankMark_bound M a)
    have hh := ih (Nat.pos_of_ne_zero hj')
    rw [Function.iterate_succ_apply',attemptTest_eq_integral]
    have hi := integrable_payoff_at_seed M q hf bf x
    apply le_trans (b := ∫ _z, c*a ∂M.proposal) (by simp)
    apply integral_mono (integrable_const _) hi
    intro z
    have hxx : c*a ≤ f x := hh _ hx
    by_cases hy : M.mass (x+z) < q
    · obtain ⟨hu,hv⟩ := massAcceptance_mem_Icc M q x (x+z)
      have hyy : c*a ≤ f (x+z) := hh _ hy.le
      change c*a ≤ attemptPayoff M q f (x,z)
      unfold attemptPayoff
      linarith only [mul_le_mul_of_nonneg_left hyy hu,
        mul_le_mul_of_nonneg_left hxx (sub_nonneg.mpr hv)]
    · simpa only [attemptPayoff,massAcceptance,ite_eq_right hy,zero_mul,sub_zero,one_mul,
        zero_add] using hxx

end ParticleReview.Moderate
