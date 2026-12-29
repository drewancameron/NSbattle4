module

public import ParticleTimeMomentClear
public import ParticleTimeMomentPeak
public import ParticleOccupancyGrowth
import ParticleHitBound
import CutoffDynamics

/-! # Quantitative upper tail for the physical cutoff below the mesh

Two blocks before the amplification window suffice. For 1 ≤ y ≤ √N
test a cut of mass y²/(NR). If R ≤ y, the ordinary N-scaled bound
applies directly. Otherwise the two blocks and the amplification
window each cost at most an exponentially small term in y, apart
from exceptional sets of probability O(N⁻²).
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ}

private theorem time_two_blocks :
    ∃ c B : ℝ, 0 < c ∧ 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ R y : ℝ, 1 ≤ y → y ≤ R →
      y ≤ sqrt (population n) →
      (runLaw M.toSamplerData n).real
        (occupancyProgress M ∅ (y^2 / (population n * R)) n 2 (occupancyStart n R))ᶜ ≤
          2 * exp (-(c*y)) + B / (population n)^2 := by
  obtain ⟨C,c,_,hc,hstep⟩ := occupancy_recursion M
  obtain ⟨B,hB,hb⟩ := hit_failure_bound (RefreshSchedule.gaussian M)
    (RefreshSchedule.gaussian_reversible M) zero_le_one (by norm_num : (1:ℝ) < 2) 4 (by decide)
  simp only [RefreshSchedule.gaussian_currentMass] at hb
  have htop : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine ⟨c/16,B,by positivity,hB,?_⟩
  filter_upwards [occupancy_length (by decide : 0 < 2),
    (tendsto_sqrt_atTop.comp htop).eventually_ge_atTop c] with n hlen hbig
  intro R y hy hR hsmall
  have hy' := zero_lt_one.trans_le hy
  have hR' := hy'.trans_le hR
  have hn : 0 < population n := by unfold population; positivity
  have hy2 : y^2 ≤ population n :=
    (pow_le_pow_left₀ hy'.le hsmall 2).trans_eq (sq_sqrt hn.le)
  let a := y^2 / (population n * R)
  have ha : a ∈ Icc (0:ℝ) 1 := ⟨by unfold a; positivity,(div_le_one (by positivity)).mpr
    (hy2.trans (le_mul_of_one_le_right hn.le (hy.trans hR)))⟩
  have hca : c*a ≤ 1 := by
    unfold a
    rw [← mul_div_assoc,div_le_one (by positivity)]
    have h₁ := mul_le_mul hbig hsmall hy'.le (sqrt_nonneg _)
    rw [Function.comp_apply,mul_self_sqrt hn.le] at h₁
    rw [sq,← mul_assoc]
    exact mul_le_mul h₁ hR hy'.le hn.le
  let μ := runLaw M.toSamplerData n
  let k := completed n 2
  let j := occupancyStart n R
  let l := occupancyLength n R 2
  let x := fun t i => μ.real (occupancyProgress M ∅ a n t i)
  obtain ⟨hkj,hll,hN⟩ := hlen R (hy.trans hR)
  obtain ⟨h₁,h₂⟩ := hstep (a := a) n MeasurableSet.empty
    (measurableSet_lt M.measurable_mass measurable_const) (by simp)
    (fun _ h => h) (by simp)
  simp only [measureReal_empty,mul_zero,sub_zero,prior_mass_cut M ha] at h₁ h₂
  have hgr := occupancy_blocks 1 (c*a) zero_le_one le_rfl (mul_nonneg hc.le ha.1)
    hca x k l 2 j hkj (fun _ _ _ _ => measureReal_nonneg)
    (fun t _ i _ => h₁ t i) (fun t ht i _ => h₂ t (ht.trans_le hN) i)
  rw [one_pow,one_mul] at hgr
  have hinit : 1 ≤ x 0 k + B / (population n)^2 := by
    have ht := hb n
    rw [show sqrt (population n)^4 = population n^2 by
      rw [show 4 = 2*2 by decide,pow_mul,sq_sqrt hn.le]] at ht
    rw [← probReal_univ (μ := μ)]
    refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans (add_le_add le_rfl ht))
    intro ω _
    rcases lt_or_ge (currentMass M n ω k) (r 1) with he|he
    · exact Or.inl ⟨he,by simp,by rw [Nat.cast_zero]; exact strictCount_nonneg ..⟩
    exact Or.inr he
  have hpow : exp (-(c*a) * l) ≤ exp (-(c/16*y)) := by
    apply exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hll (mul_nonneg hc.le ha.1)
    have he : c*a * (population n * R / (8 * (↑(2:ℕ):ℝ))) = c/16*y^2 := by
      unfold a
      push_cast
      field_simp
      norm_num
    rw [he] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left (show y ≤ y^2 by nlinarith only [hy])
      (show 0 ≤ c/16 by positivity)]
  have hme := measurable_occupancyProgress (M := M) MeasurableSet.empty a n 2 j
  have hme' := ((deletionSigma_le_completed_succ M.toSamplerData n j).trans
    ((completedFiltration M.toSamplerData n).le _)) _ hme
  rw [probReal_compl_eq_one_sub hme']
  have hx : x 0 k ≤ 1 := measureReal_le_one
  have hx' : 0 ≤ x 0 k := measureReal_nonneg
  change 1 - x 2 j ≤ _
  linarith only [hinit,hgr,hpow,mul_le_of_le_one_right (exp_pos (-(c*a) * l)).le hx,
    mul_nonneg (sq_nonneg (exp (-(c*a) * l))) hx']

private theorem time_exp_cube {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    exp (-(c*y)) ≤ (3/c)^3 / y^3 := by
  have hh : c*y/3 ≤ exp (c*y/3) :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  have hp := pow_le_pow_left₀ (by positivity) hh 3
  rw [← exp_nat_mul,show (↑(3:ℕ):ℝ)*(c*y/3) = c*y by push_cast; ring] at hp
  rw [exp_neg]
  refine (inv_anti₀ (by positivity) hp).trans_eq ?_
  field_simp


/-- Uniform upper bound in the range needed for second moments.
The row at which the estimate starts is independent of y. -/
theorem time_occupancy_tail (hδ : ∀ n, 0 < δ n) (U : ℝ)
    (hU : ∀ᶠ n in atTop, population n * δ n ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ y : ℝ, 1 ≤ y → y ≤ sqrt (population n) →
      (runLaw M.toSamplerData n).real {ω | y^2 / (population n * occupancyScale n (δ n)) ≤
        currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))} ≤ C / y ^ 3 := by
  obtain ⟨C,hC,hq⟩ := time_cutoff_tail M hδ U hU
  obtain ⟨c,B,hc,hB,he⟩ := time_two_blocks M
  obtain ⟨W,D,hW,hD,hc'⟩ := time_clear_bound M U
  refine ⟨max C (2*(3/c)^3+B+(W*(3/(1/8))^3+D)),by positivity,?_⟩
  filter_upwards [hq,he,hc',hU] with n hqn hen hcn hn
  intro y hy hsmall
  let R := occupancyScale n (δ n)
  let j := occupancyStart n R
  let a := y^2 / (population n * R)
  have hy' := zero_lt_one.trans_le hy
  have hN : 0 < population n := by unfold population; positivity
  have hR : 0 < R := occupancyScale_pos ..
  rcases le_total R y with hr|hr
  · refine (measureReal_mono ?_).trans ((hqn y hy).trans
      (div_le_div_of_nonneg_right (le_max_left ..) (by positivity)))
    intro ω hω
    have hh : y ≤ population n * a := by
      rw [show population n * a = y^2/R by unfold a; field_simp]
      exact (le_div_iff₀ hR).mpr (by rw [sq]; exact mul_le_mul_of_nonneg_left hr hy'.le)
    exact hh.trans (mul_le_mul_of_nonneg_left hω hN.le)
  have hg := hen R y hy hr hsmall
  have hm := measurable_occupancyProgress (M := M) MeasurableSet.empty a n 2 j
  have hf := hcn (hδ n) hn (a := a) hm (fun _ hω => by simpa only [Nat.cast_ofNat] using hω.2.2)
  have hY : y^3 ≤ population n ^ 2 := by
    have hh := pow_le_pow_left₀ hy'.le hsmall 4
    rw [show 4 = 2*2 by decide,pow_mul (sqrt _),sq_sqrt hN.le] at hh
    exact (pow_le_pow_right₀ hy (by decide : 3 ≤ 4)).trans hh
  have hu : exp (-(R/8)) ≤ (3/(1/8))^3 / y^3 := by
    refine (exp_le_exp.mpr ?_).trans (time_exp_cube (by norm_num : (0:ℝ) < 1/8) hy')
    linarith only [hr]
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    ((add_le_add hg hf).trans (le_trans ?_ (div_le_div_of_nonneg_right (le_max_right ..)
      (by positivity)))))
  · intro ω hω
    exact or_iff_not_imp_left.mpr fun he' => ⟨not_not.mp he',hω⟩
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (time_exp_cube hc hy') zero_le_two)
    (div_le_div_of_nonneg_left hB (by positivity) hY))
    (add_le_add (mul_le_mul_of_nonneg_left hu hW.le)
    (div_le_div_of_nonneg_left hD (by positivity) hY))).trans_eq ?_
  ring

end ParticleReview.Shrinking
