module

public import ParticleLateSmallKernelRank
import EvidenceCompactQuadrature
import all ParticleScaleMinorization
import all CutoffCellIteration
import AngularTrace
import FluidUniqueness

/-! # A lower entrance probability for the fixed Gaussian walk

On the compact region containing the late live cloud, the Gaussian
density of every displacement is bounded below. The acceptance ratio
then pays for the prior density of the proposed destination. The last
attempt gives a uniform entrance probability even for a tied seed. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set NestedSampling
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview.Shrinking
variable {d : ℕ}

private theorem density_pos (D : SamplerData d) (e : Point d) : 0 < D.proposalDensity e := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt D.S)
  have hu : IsUnit L := by
    change IsUnit ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).toRingEquiv (CFC.sqrt D.S))
    rw [isUnit_map_iff]
    exact (CFC.isUnit_sqrt_iff _ D.S_pos.posSemidef.nonneg).mpr D.S_pos.isUnit
  have hd : L.toLinearMap.det ≠ 0 := by
    obtain ⟨u, hu⟩ := hu
    rw [← hu]
    exact (ContinuousLinearEquiv.unitsEquiv ℝ _ u).toLinearEquiv.isUnit_det'.ne_zero
  apply mul_pos (abs_pos.mpr (inv_ne_zero hd))
  apply Finset.prod_pos
  intro i _
  unfold gaussianPDFReal
  positivity

private theorem compact_floor (p g : Point d → ℝ) (hp : Continuous p) (hg : Continuous g)
    (hp' : ∀ x, 0 < p x) (hg' : ∀ x, 0 < g x) {K : Set (Point d)}
    (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y, x ∈ K → y ∈ K → c * max (p x) (p y) ≤ g (y-x) := by
  obtain ⟨z,_,hz⟩ := hK.exists_isMaxOn hne hp.continuousOn
  have hcont : Continuous (fun u : Point d × Point d => g (u.2-u.1)) :=
    hg.comp (continuous_snd.sub continuous_fst)
  obtain ⟨u,_,hu⟩ := (hK.prod hK).exists_isMinOn (hne.prod hne) hcont.continuousOn
  have hc := div_pos (hg' (u.2-u.1)) (hp' z)
  refine ⟨_,hc,?_⟩
  intro x y hx hy
  apply (mul_le_mul_of_nonneg_left (max_le (hz hx) (hz hy)) hc.le).trans
  rw [div_mul_cancel₀ _ (hp' z).ne']
  exact hu (show (x,y) ∈ K ×ˢ K from ⟨hx,hy⟩)

private theorem peak_kernel_floor (M : Model d) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y, M.mass x < r 1 → M.mass y < r 1 →
      c * max (M.p x) (M.p y) ≤ M.toSamplerData.proposalDensity (y-x) := by
  have h : r 1 ∈ Ioo 0 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr zero_lt_one)⟩
  let v := M.energyMassIso.symm ⟨r 1,h⟩
  have he : M.sublevelCDF v = r 1 :=
    (M.energyMassIso_apply v).symm.trans (congrArg Subtype.val (M.energyMassIso.apply_symm_apply _))
  obtain ⟨K,hK,hsub⟩ := Filter.mem_cocompact.mp
    (M.tendsto_potential_cocompact (Ici_mem_atTop (v:ℝ)))
  have hin (y) (hy : M.mass y < r 1) : y ∈ K := by
    by_contra hn
    exact hy.not_ge (he.symm.le.trans
      (M.monotone_sublevelCDF (show (v:ℝ) ≤ M.V y from hsub hn)))
  obtain ⟨m,hm⟩ := M.minimum_zero
  have hne : K.Nonempty := ⟨m,hin m (((M.mass_eq_zero_iff m).mpr hm).trans_lt h.1)⟩
  obtain ⟨c,hc,hc'⟩ := compact_floor M.p M.toSamplerData.proposalDensity
    M.p_smooth.continuous M.toSamplerData.continuous_proposalDensity M.p_pos
    (density_pos _) hK hne
  exact ⟨c,hc,fun x y hx hy => hc' x y (hin x hx) (hin y hy)⟩

private theorem rank_attempt_lower (M : Model d) :
    ∃ c : ℝ, 0 < c ∧ ∀ {a q : ℝ}, 0 < a → a ≤ q → q < r 1 → ∀ x, M.mass x ≤ q →
      c*a ≤ attemptTest M q (rankMark M a) x := by
  obtain ⟨c,hc,h⟩ := peak_kernel_floor M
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
    ⟨ha.le,haq.trans (hq.le.trans (Real.exp_le_one_iff.mpr (by norm_num)))⟩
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

theorem gaussian_rank_minor (M : Model d) :
    ∃ c : ℝ, 0 < c ∧ ∀ {a q : ℝ}, 0 < a → a ≤ q → q < r 1 → ∀ x, M.mass x ≤ q →
      c*a ≤ replacementTest M q (rankMark M a) x := by
  obtain ⟨c,hc,h⟩ := rank_attempt_lower M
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

end ParticleReview.Shrinking
