module

public import ParticleMeshDrift
public import ParticleMeshBirthCount

/-! # All later rank totals from a fixed integer prefix

Take the prefix large first for the desired accuracy, then the population.
The bound includes every completed index on the infinite row. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {a C D : ℝ} {n j k : ℕ}

private theorem meshEnd_remainder (M : Model d) (a : ℝ) (n k : ℕ)
    (ω : Noise M.toSamplerData n) :
    |meshTotal M a n ω k - meshTotal M a n ω (min k (meshEnd n))| ≤ 2 / population n := by
  have hp : 0 < population n := by unfold population; positivity
  rcases le_total k (meshEnd n) with h|h
  · rw [min_eq_left h,sub_self,abs_zero]
    positivity
  rw [min_eq_right h,meshTotal,meshTotal,← mul_sub,abs_mul,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left (gridTotal_tail _ (rankMark_bound M _) n ω h) hp.le).trans ?_
  rw [mul_one,mul_left_comm,show (2:ℝ) / population n = 2 * (1 / population n) by ring]
  exact mul_le_mul_of_nonneg_left (meshEnd_weight n) two_pos.le

private theorem mesh_integer (n J : ℕ) : (completed n J : ℝ) / population n = J := by
  have ht := remainingWeight_integer n J
  rw [remainingWeight,neg_div] at ht
  have ht := neg_injective (exp_injective ht)
  exact ht

private theorem mesh_noise (M : Model d) (ha : 0 ≤ a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, a ≤ population n → ∀ J : ℕ,
      L2Cap (runLaw M.toSamplerData n) (fun ω => sqrt (population n) *
        lateNoiseSup (.gaussian M) (rankMark M (a/population n)) n (completed n J) ω)
        (B * sqrt ((a+1)*exp (-(J:ℝ)))) := by
  obtain ⟨B,hB,h⟩ := gaussian_small_noise_discounted M
  refine ⟨B,hB,?_⟩
  intro n hn J
  have hp : 0 < population n := by unfold population; positivity
  have hv : a/population n ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hp).mpr hn⟩
  apply (((h n (completed n J) hv).2 (rankMark_measurable M _) (rankMark_bound M _)
    (fun _ hx => ite_eq_right hx.not_gt)).mul (sqrt_nonneg (population n))).weaken
  rw [remainingWeight_integer,← add_div,div_mul_eq_mul_div,sqrt_div (by positivity),
    mul_left_comm,mul_div_cancel₀ _ (sqrt_pos.mpr hp).ne']

/-- Discounted tail estimate (3). Both thresholds are arbitrary positive
reals. The event quantifies over all k after the prefix, without a cap. -/
theorem meshTotal_tail (M : Model d) (ha : 0 ≤ a) {ε η : ℝ} (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      ∃ k ≥ completed n J, ε ≤ |meshTotal M a n ω k -
        meshTotal M a n ω (completed n J)|} ≤ η := by
  let S := RefreshSchedule.gaussian M
  obtain ⟨C,hC⟩ := walkBound_exists M
  obtain ⟨D,hD,hd⟩ := gaussian_rank_kernel M
  obtain ⟨B,hB,hb⟩ := mesh_noise M ha
  obtain ⟨A,hA,hu⟩ := meshTotal_majorant M ha
  obtain ⟨c,hc,hq⟩ := meshCutoff_tail S (RefreshSchedule.gaussian_reversible M)
  let F (J : ℕ) := 2 * ((1+1/c) * exp (-(c * J)))
  let G (J : ℕ) := B * sqrt ((a+1)*exp (-(J:ℝ))) +
    (4+D*a)*exp (-(J:ℝ)) + (C*F J)*A
  have hG : Tendsto G atTop (𝓝 0) := by
    have ht := tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hf := tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc)
    have hh := ((((ht.const_mul (a+1)).sqrt.const_mul B).add
      (ht.const_mul (4+D*a))).add (((hf.const_mul (1+1/c)).const_mul 2 |>.const_mul C).mul_const A))
    simpa only [G,F,Function.comp_apply,mul_zero, sqrt_zero, add_zero, zero_mul] using hh
  have hn : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp hn).const_mul_atTop two_pos
  have hh : 0 < ε/2 := half_pos he
  have hη' : 0 < η/2 := half_pos hη
  filter_upwards [hG.eventually_le_const (mul_pos hη' hh)] with J hJ
  filter_upwards [hq.eventually_le_const hη', hn.eventually (eventually_ge_atTop a),
    hlog.eventually (eventually_ge_atTop (J:ℝ)), (hn.const_div_atTop 2).eventually_le_const hh]
    with n hqn hna hln hne
  let j := completed n J
  have hp : 0 < population n := by unfold population; positivity
  have hj : j ≤ meshEnd n := (Nat.floor_mono (mul_le_mul_of_nonneg_left hln hp.le)).trans
    (Nat.le_succ _)
  obtain ⟨U,hU,hu',hU'⟩ := hu n hna
  have hCp := hC.pos
  have hf : 0 ≤ F J := by unfold F; positivity
  have hcap := ((hb n hna J).add
    (L2Cap.const (runLaw M.toSamplerData n)
      (show 0 ≤ (4+D*a) * exp (-(J:ℝ)) by positivity))).add
        ((L2Cap.of_norm hU hu').mul (show 0 ≤ C * F J by positivity))
  have hbnd := (Small.cap_exception hcap hh).trans ((div_le_iff₀ hh).mpr hJ)
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hqn hbnd).trans_eq (add_halves η)))
  rintro ω ⟨k,hk,hbad⟩
  apply or_iff_not_imp_left.mpr
  intro hgood
  let l := min k (meshEnd n)
  have hjl : j ≤ l := le_min hk hj
  have hq' : ∑ i ∈ Finset.Ico j l, S.currentMass n ω i / population n ≤ F J := by
    have h := le_of_not_gt fun h => hgood ⟨j,l,hjl,min_le_right ..,h⟩
    rw [show (j:ℝ) / population n = J from mesh_integer n J] at h
    exact h
  have hv : a/population n ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hp).mpr hna⟩
  have ht := meshTotal_increment hC hD ha (hd _ hv) ω hjl
    (fun i => (hU' ω i).trans (le_abs_self _)) (abs_nonneg _)
  dsimp only at ht
  rw [remainingWeight_integer] at ht
  have hw := mul_le_mul_of_nonneg_left hq' (show 0 ≤ C*|U ω| by positivity)
  have hx := hbad.trans ((abs_sub_le _ (meshTotal M a n ω l) _).trans (add_le_add
    ((meshEnd_remainder M a n k ω).trans hne) ht))
  change ε/2 ≤ sqrt (population n) * lateNoiseSup S (rankMark M (a/population n)) n j ω +
    (4+D*a)*exp (-(J:ℝ)) + (C*F J)*|U ω|
  linarith only [hx,hw]

end ParticleReview.Shrinking
