module

public import BirthGaussianLimit
public import BirthVarianceSum
public import BirthVarianceL1
import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Stable characteristic functions and scalar CLT for event-time birth tests -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
namespace NestedSampling
variable {d : ℕ}

/-- Initial-weighted Gaussian factorization for the actual event-time birth sum,
at every fixed horizon endpoint. -/
theorem eventBirth_charFun (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (f : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    {B : ℝ} (hb : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (uf : UniformTimeTest H f)
    (t : ClockInterval H)
    (A : ∀ n, Noise M.toSamplerData n → ℂ)
    (hA : ∀ n, Measurable[completedFiltration M.toSamplerData n 0] (A n)) (bA : ∀ n ω, ‖A n ω‖ ≤ 1)
    (u : ℝ) :
    let D := M.toSamplerData
    let X (n k : ℕ) := birthInnovation D n k (f (((k+1 : ℕ) : ℝ) / population n))
    let v := ∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) (f s) (f s)
    Tendsto (fun n => (∫ ω, A n ω * Complex.exp (((u/Real.sqrt (population n)) *
      ∑ k ∈ Finset.range (completed n t), X n k ω : ℝ) * Complex.I) ∂runLaw D n) -
      (∫ ω, A n ω ∂runLaw D n) * (Real.exp (-(u^2/2) * v) : ℂ)) atTop (𝓝 0) := by
  intro D X v
  let K n := completed n t
  let a (n k : ℕ) := ((k+1 : ℕ) : ℝ) / population n
  let b (n k : ℕ) := projIcc 0 H hH (a n k)
  let F n k := f (b n k)
  let V n k := testCov (fluidLiveMean M (b n k)) (F n k) (F n k)
  let Y n k := birthInnovation D n k (F n k)
  let Q n k := (runLaw D n)[Y n k * Y n k | completedFiltration D n k]
  have hN (n) : 0 < population n := by dsimp [population]; positivity
  have hK n : (K n : ℝ) ≤ (t:ℝ) * population n := by
    rw [mul_comm]; exact Nat.floor_le (mul_nonneg (hN n).le t.2.1)
  have hgrid n k (hk : k ∈ Finset.range (K n)) : a n k ∈ Icc 0 H := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (hN n).le, ((div_le_iff₀ (hN n)).mpr ?_).trans t.2.2⟩
    exact le_trans (by exact_mod_cast Finset.mem_range.mp hk : ((k+1 : ℕ) : ℝ) ≤ K n) (hK n)
  have he n k (hk : k ∈ Finset.range (K n)) : (b n k : ℝ) = a n k :=
    congrArg Subtype.val (projIcc_of_mem hH (hgrid n k hk))
  have eX n k (hk : k ∈ Finset.range (K n)) : Y n k = X n k := by simp only [Y,F,X,he n k hk]; rfl
  have eQ n k (hk : k ∈ Finset.range (K n)) :
      Q n k = (runLaw D n)[X n k * X n k | completedFiltration D n k] := by simp only [Q,eX n k hk]
  have eV n k (hk : k ∈ Finset.range (K n)) :
      V n k = testCov (fluidLiveMean M (a n k)) (f (a n k)) (f (a n k)) := by simp only [V,F,he n k hk]
  have hL' : Tendsto (fun n => (∑ k ∈ Finset.range (K n), ∫ ω, |Q n k ω - V n k| ∂runLaw D n) /
      population n) atTop (𝓝 0) := by
    have hL := completed_event_covariance_L1 M hH f f hf hf hb hb uf uf t
    simp only [← Nat.cast_add_one] at hL
    convert hL using 1
    funext n
    congr 1
    exact Finset.sum_congr rfl fun k hk => by rw [eQ n k hk, eV n k hk]
  have hprob (ε) (hε : 0 < ε) : Tendsto (fun n => runLaw D n {ω | ε ≤
      |v - (∑ k ∈ Finset.range (K n), Q n k ω) / population n|}) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (completedBorelTimeBirthBracketLLN_right M hH f f hf hf hb hb uf uf hε) (fun _ => bot_le)
    intro n
    apply measure_mono
    intro ω hω
    refine ⟨t, ?_⟩
    change ε ≤ |v - _| at hω ⊢
    convert hω using 4
    exact Finset.sum_congr rfl fun k hk => congrFun (eQ n k hk).symm ω
  have hS := varianceSum_tendsto_of_bracket D K Q (fun _ _ => integrable_condExp) V hprob hL'
  have hV n k : V n k ∈ Icc 0 (B^2) := fluidLiveVariance_bounds M hH (b n k) (hf _ (b n k).2) (hb _ (b n k).2)
  have h := birth_charFun_gaussian_limit D K hK A hA bA F
    (fun n k => hf _ (b n k).2) (fun n k => hb _ (b n k).2) V (fun n k => (hV n k).1)
    (fun n k => (hV n k).2) hS hL' u
  convert h using 1
  funext n
  congr 2
  funext ω
  have eqsum := Finset.sum_congr (s₁ := Finset.range (K n)) rfl fun k hk => congrFun (eX n k hk).symm ω
  simp only [eqsum, K, Y]


/-- For a uniformly time-continuous bounded Borel test, the completed birth
innovation sum divided by √N converges to the centred Gaussian with variance
given by the integral of its fluid live-law variance. -/
theorem eventBirth_clt (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (f : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    {B : ℝ} (hb : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (uf : UniformTimeTest H f)
    (t : ClockInterval H) :
    let D := M.toSamplerData
    let S (n : ℕ) (ω : Noise D n) := (∑ k ∈ Finset.range (completed n t),
      birthInnovation D n k (f (((k+1 : ℕ) : ℝ) / population n)) ω) / Real.sqrt (population n)
    let v := ∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) (f s) (f s)
    TendstoInDistribution S atTop id (runLaw D) (gaussianReal 0 v.toNNReal) := by
  intro D S v
  have hS (n) : Measurable (S n) := by
    apply Measurable.div_const
    apply Finset.measurable_sum
    intro k hk
    have hN : 0 < population n := by unfold population; positivity
    have hgrid : ((k+1 : ℕ) : ℝ) / population n ∈ Icc 0 H := by
      refine ⟨div_nonneg (Nat.cast_nonneg _) hN.le, ((div_le_iff₀ hN).mpr ?_).trans t.2.2⟩
      rw [mul_comm]
      exact (show ((k+1 : ℕ) : ℝ) ≤ completed n t by exact_mod_cast Finset.mem_range.mp hk).trans
        (Nat.floor_le (mul_nonneg hN.le t.2.1))
    exact (measurable_birthInnovation_completed D n k _ (hf _ hgrid) ⟨_,hb _ hgrid⟩).mono
      ((completedFiltration D n).le _) le_rfl
  have hv : 0 ≤ v := intervalIntegral.integral_nonneg t.2.1 fun s hs =>
    (fluidLiveVariance_bounds M hH ⟨s,hs.1,hs.2.trans t.2.2⟩
      (hf s ⟨hs.1,hs.2.trans t.2.2⟩) (hb s ⟨hs.1,hs.2.trans t.2.2⟩)).1
  apply TendstoInDistribution.of_tendsto_charFun (fun n => (hS n).aemeasurable) aemeasurable_id
  intro u
  have h := eventBirth_charFun M hH f hf hb uf t (fun _ _ => 1) (fun _ => measurable_const)
    (fun _ _ => (norm_one (α := ℂ)).le) u
  rw [Measure.map_id, charFun_gaussianReal]
  have htarget : Complex.exp ((u : ℂ) * (0:ℝ) * Complex.I -
      (v.toNNReal : ℂ) * (u:ℂ)^2 / 2) = (Real.exp (-(u^2/2)*v) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    rw [Real.coe_toNNReal _ hv]
    ring
  rw [htarget, ← tendsto_sub_nhds_zero_iff]
  convert h using 1
  funext n
  rw [charFun_apply_real, integral_map (hS n).aemeasurable (by fun_prop)]
  simp only [one_mul, integral_const, probReal_univ, one_smul]
  congr 2
  funext ω
  let q := ∑ k ∈ Finset.range (completed n t), birthInnovation D n k
    (f (((k+1 : ℕ) : ℝ)/population n)) ω
  change Complex.exp ((u : ℂ) * ((q / Real.sqrt (population n) : ℝ) : ℂ) * Complex.I) =
    Complex.exp (((u/Real.sqrt (population n) * q : ℝ) : ℂ) * Complex.I)
  congr 1
  push_cast
  ring

end NestedSampling
