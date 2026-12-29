module

public import ParticleTimeWideProposal
import all KernelComparison
import MassGeometry

/-! # Two ways to preserve a highest likelihood

Before the live minimum has reached a sufficiently high proposal
quantile, each attempt can stay in the same likelihood band. Once
that minimum is high enough, proposing below the deletion threshold
at every attempt preserves its likelihood. Both bounds are uniform in the
seed, the deletion threshold and the population size.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- With j attempts remaining, the walk starts in B j. Each useful
proposal either enters B (j-1) or forces a rejection. The nesting
allows Metropolis rejections in the former case too. -/
private theorem wide_guide (x z : Point d) {A : Set (Point d)} (hA : MeasurableSet A)
    (B : ℕ → Set (Point d)) (h₀ : B 0 ⊆ A) (hx : x ∈ B M.T)
    {b : ℝ} (hb : 0 < b)
    (hstep : ∀ (j : ℕ) (y : Point d), y ∈ B (j+1) → y ∈ B j ∧
      b ≤ M.proposal.real {e | y+e ∈ B j ∨ M.likelihood (y+e) ≤ M.likelihood z}) :
    b^M.T ≤ replacementTest M (M.mass z) (A.indicator (fun _ => 1)) x := by
  let q := M.mass z
  let f := A.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hA
  have bf (y) : |f y| ≤ 1 := by by_cases h : y ∈ A <;> simp [f,h]
  have hn (j : ℕ) : 0 ≤ (attemptTest M q)^[j] f := by
    induction j with
    | zero => exact fun y => indicator_nonneg (fun _ _ => zero_le_one) y
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact attemptTest_nonneg M q ih
  suffices ∀ (j : ℕ) (y : Point d), y ∈ B j → b^j ≤ (attemptTest M q)^[j] f y from
    this M.T x hx
  intro j
  induction j with
  | zero =>
    intro y hy
    rw [pow_zero,Function.iterate_zero_apply]
    exact (indicator_of_mem (h₀ hy) (fun _ => (1:ℝ))).ge
  | succ j ih =>
    intro y hy
    obtain ⟨hy',he⟩ := hstep j y hy
    let g := (attemptTest M q)^[j] f
    have hg : 0 ≤ g := hn j
    have hi := integrable_attemptPayoff M q (measurable_iterate_attemptTest M q j hf)
      (abs_iterate_attemptTest_le M q j bf) y
    have hp (e) : 0 ≤ attemptPayoff M q g (y,e) := by
      have ha := massAcceptance_mem_Icc M q y (y+e)
      exact add_nonneg (mul_nonneg ha.1 (hg _)) (mul_nonneg (sub_nonneg.mpr ha.2) (hg _))
    rw [pow_succ,Function.iterate_succ_apply',attemptTest_eq_integral]
    refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hp) hi (b^j))
    refine mul_le_mul_of_nonneg_left (he.trans (measureReal_mono ?_)) (by positivity)
    intro e he
    change b^j ≤ attemptPayoff M q g (y,e)
    rcases he with h|h
    · let α := massAcceptance M q y (y+e)
      have ha : α ∈ Icc (0:ℝ) 1 := massAcceptance_mem_Icc ..
      calc
        b^j = α * b^j + (1-α) * b^j := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (ih _ h) ha.1)
          (mul_le_mul_of_nonneg_left (ih _ hy') (sub_nonneg.mpr ha.2))
    have hq : ¬ M.mass (y+e) < q := fun h' =>
      h.not_gt ((M.likelihood_lt_iff_mass_lt z _).mpr h')
    simpa only [attemptPayoff,massAcceptance,ite_eq_right hq,zero_mul,zero_add,sub_zero,one_mul]
      using (show b^j ≤ g y from ih y hy')

/-- A common positive lower bound for the band move, and for exact
copying whenever the proposal CDF at the deleted level is large. -/
theorem time_wide_kernel :
    ∃ ε b : ℝ, ε ∈ Ioc (0:ℝ) (1/2) ∧ b ∈ Ioc (0:ℝ) 1 ∧ ∀ x z : Point d,
      (b ≤ replacementTest M (M.mass z)
        ({y | M.likelihood y ≤ M.likelihood x ∧ ε ≤ holdCDF M x (M.likelihood y)}.indicator
          (fun _ => 1)) x) ∧
      (ε ≤ holdCDF M x (M.likelihood z) → b ≤ replacementTest M (M.mass z)
        ({y | M.likelihood y = M.likelihood x}.indicator (fun _ => 1)) x) := by
  obtain ⟨ε,c,hε,hc,hband⟩ := holdCDF_band M
  have hp : 0 < min c ε := lt_min hc hε.1
  have h₁ : min c ε ≤ 1 := (min_le_right ..).trans (hε.2.trans (by norm_num))
  refine ⟨ε,(min c ε)^M.T,hε,⟨pow_pos hp _,pow_le_one₀ hp.le h₁⟩,fun x z => ?_⟩
  have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  constructor
  · let A := {y | M.likelihood y ≤ M.likelihood x ∧ ε ≤ holdCDF M x (M.likelihood y)}
    have hA : MeasurableSet A := (measurableSet_le hL measurable_const).inter
      (measurableSet_le measurable_const
        ((holdCDF_measurable M).comp (measurable_const.prodMk hL)))
    let B (j : ℕ) := {y | y ∈ A ∧ ‖y-x‖ + j ≤ (M.T:ℝ)}
    have hx : x ∈ B M.T := ⟨⟨le_rfl,hε.2.trans (holdCDF_half M x)⟩,by simp⟩
    refine wide_guide M x z hA B (fun _ h => h.1) hx hp ?_
    intro j y hy
    obtain ⟨hya,hyb⟩ := hy
    rw [Nat.cast_succ] at hyb
    have hdist : ‖y-x‖ ≤ M.T := by linarith only [hyb,Nat.cast_nonneg (α := ℝ) j]
    refine ⟨⟨hya,by linarith only [hyb]⟩,
      (min_le_left ..).trans ((hband x y hdist).trans (measureReal_mono ?_))⟩
    rintro e ⟨he,hle,hcdf⟩
    refine Or.inl ⟨⟨hle.trans hya.1,hcdf⟩,?_⟩
    rw [add_sub_right_comm]
    linarith only [norm_add_le (y-x) e,hyb,he]
  · intro hz
    have hA : MeasurableSet {y | M.likelihood y = M.likelihood x} :=
      measurableSet_eq_fun hL measurable_const
    refine wide_guide M x z hA (fun _ => {x}) ?_ (mem_singleton x) hp ?_
    · rintro y rfl
      rfl
    rintro j y (rfl : y = x)
    exact ⟨mem_singleton _,(min_le_right ..).trans (hz.trans
      (measureReal_mono (fun _ h => Or.inr h)))⟩

end ParticleReview.Shrinking
