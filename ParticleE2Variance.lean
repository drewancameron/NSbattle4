module

public import ParticleE2Comparison
public import ParticleE2Acceptance
public import ParticleE2Integral
public import ParticleSupportedMean
import EvidenceLikelihoodVariance
import RefreshXiCovariance

/-! # E2. Replacing the square of the clock response

The constrained mean is one at every intermediate time. This makes the
second-moment comparison cost only one copy of the uniform error bound,
even though the response itself can grow exponentially. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling ProbabilityTheory
open scoped Topology
namespace ParticleReview
variable {d : ℕ} (M : Model d) {s b : ℝ}

def rareVariance (s b : ℝ) : ℝ :=
  testCov (fluidLiveMean M s) (rareClock M s b) (rareClock M s b)

theorem rareClock_mean (hs : 0 ≤ s) (hsb : s ≤ b) :
    fluidLiveMean M s (rareClock M s b) = 1 := by
  rw [rareClock_eq_refresh,fluidLiveMean_backward_cut _ (RefreshSchedule.gaussian_reversible M) hs hsb
    measurable_const (C := 1) (fun _ => by norm_num),fluidLiveMean_one M (hs.trans hsb)]

theorem rareClock_comparison :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 1 ≤ b → ∀ s : ℝ, 0 ≤ s → s ≤ b → ∀ x,
      rareClock M s b x - rareResponse M s b x ∈ Icc 0 (C * (b-s) * r s) := by
  obtain ⟨C,hC,h⟩ := rareRemainder_bound M
  exact ⟨C,hC,fun _ hb _ hs hsb => rareComparison M C hC h hb hs hsb⟩

private theorem rareClock_memLp (hs : 0 ≤ s) (hsb : s ≤ b) :
    MemLp (rareClock M s b) 2 (trimmedLaw M s) := by
  let := trimmedLaw_probability M hs
  exact MemLp.of_bound (measurable_rareClock M hs hsb).aestronglyMeasurable _
    (ae_of_all _ (abs_rareClock_le M hs hsb))

theorem rareVariance_bound (hb : 1 ≤ b) (hs : 0 ≤ s) (hsb : s ≤ b) :
    r b * rareVariance M s b ∈ Icc 0 (r s) := by
  let := trimmedLaw_probability M hs
  have hL := rareClock_memLp M hs hsb
  have hm := rareClock_mean M hs hsb
  constructor
  · rw [rareVariance,liveVariance_eq M hs hL]
    exact mul_nonneg (Real.exp_pos _).le (variance_nonneg _ _)
  obtain ⟨_,_,hc⟩ := rareClock_comparison M
  have hpos (x) : 0 ≤ rareClock M s b x :=
    (rareResponse_mem_Icc M hsb x).1.trans (sub_nonneg.mp (hc b hb s hs hsb x).1)
  have hsq : fluidLiveMean M s (fun x => rareClock M s b x * rareClock M s b x) ≤
      Real.exp (b-s) * fluidLiveMean M s (rareClock M s b) := by
    rw [← integral_trimmedLaw,← integral_trimmedLaw,← integral_const_mul]
    exact integral_mono (hL.integrable_mul hL)
      ((hL.integrable (by norm_num)).const_mul _) fun x =>
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (abs_rareClock_le M hs hsb x)) (hpos x)
  rw [rareVariance,testCov,hm]
  rw [hm,mul_one] at hsq
  refine (mul_le_mul_of_nonneg_left ((sub_le_self _ (by norm_num)).trans hsq)
    (show 0 ≤ r b from (Real.exp_pos _).le)).trans_eq ?_
  rw [r,r,← Real.exp_add]; congr 1; ring

private theorem square_gap (hs : 0 ≤ s) (hsb : s ≤ b) {E : ℝ}
    (h : ∀ x, rareClock M s b x - rareResponse M s b x ∈ Icc 0 E) :
    fluidLiveMean M s (fun x => rareClock M s b x * rareClock M s b x) -
    fluidLiveMean M s (fun x => rareResponse M s b x * rareResponse M s b x) ∈ Icc 0 (2*E) := by
  let := trimmedLaw_probability M hs
  let w := rareClock M s b
  let u := rareResponse M s b
  have hw := rareClock_memLp M hs hsb
  have hu : MemLp u 2 (trimmedLaw M s) := by
    refine MemLp.of_bound (measurable_rareResponse M s b).aestronglyMeasurable
      (Real.exp (b-s)) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (rareResponse_mem_Icc M hsb x).1]
    exact (rareResponse_mem_Icc M hsb x).2
  have hww : Integrable (fun x => w x * w x) (trimmedLaw M s) := hw.integrable_mul hw
  have huu : Integrable (fun x => u x * u x) (trimmedLaw M s) := hu.integrable_mul hu
  have hi := hww.sub huu
  have he : (∫ x, (2*E) * w x ∂trimmedLaw M s) = 2*E := by
    rw [integral_const_mul, integral_trimmedLaw,rareClock_mean M hs hsb,mul_one]
  rw [← integral_trimmedLaw,← integral_trimmedLaw,← integral_sub hww huu]
  have hp (x) : 0 ≤ u x := (rareResponse_mem_Icc M hsb x).1
  have hle (x) : u x ≤ w x := sub_nonneg.mp (h x).1
  constructor
  · exact integral_nonneg fun x => sub_nonneg.mpr
      (mul_self_le_mul_self (hp x) (hle x))
  · refine (integral_mono hi ((hw.integrable (by norm_num)).const_mul (2*E)) ?_).trans_eq he
    intro x
    change w x * w x - u x * u x ≤ 2*E * w x
    have hx : w x - u x ≤ E := (h x).2
    nlinarith only [sq_nonneg (w x - u x),mul_le_mul_of_nonneg_right hx ((hp x).trans (hle x))]

/-- Pointwise in the earlier time, including the initial law. -/
theorem rareVariance_limit {x : Point d} (hx : M.V x = 0) (hs : 0 ≤ s) :
    Tendsto (fun b => r b * rareVariance M s b) atTop (𝓝 (r s * rareDecay M x s)) := by
  obtain ⟨C,hC,h⟩ := rareClock_comparison M
  have hr : Tendsto r atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have hbr : Tendsto (fun b => b * r b) atTop (𝓝 0) := by
    simpa only [pow_one,r] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hgap : Tendsto (fun b => r b * (fluidLiveMean M s
      (fun y => rareClock M s b y * rareClock M s b y) -
      fluidLiveMean M s (fun y => rareResponse M s b y * rareResponse M s b y)))
      atTop (𝓝 0) := by
    have ht := ((hbr.sub (hr.const_mul s)).const_mul (2*C*r s))
    simp only [mul_zero,sub_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop s] with b hb hsb
      exact mul_nonneg (Real.exp_pos _).le (square_gap M hs hsb (h b hb s hs hsb)).1
    · filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop s] with b hb hsb
      refine (mul_le_mul_of_nonneg_left (square_gap M hs hsb (h b hb s hs hsb)).2
        (show 0 ≤ r b from (Real.exp_pos _).le)).trans_eq ?_
      ring
  have ht := ((rareResponse_limit M (rareHolding_tail M) hx hs).add hgap).sub hr
  rw [add_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop s] with b hsb
  rw [rareVariance,testCov,rareClock_mean M hs hsb]
  ring

theorem rareVariance_integrableOn (hb : 0 ≤ b) :
    IntegrableOn (fun s => rareVariance M s b) (Ioo 0 b) := by
  let S := RefreshSchedule.gaussian M
  have hm : Measurable (cutTest M (r b) (fun _ => 1)) :=
    Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
      measurable_const measurable_const
  have hf : ∃ C : ℝ, ∀ x, |cutTest M (r b) (fun _ => 1) x| ≤ C :=
    ⟨1,fun x => by unfold cutTest; split <;> simp⟩
  simpa only [rareVariance, rareClock_eq_refresh,min_self] using
    refreshBackwardBirthCov_integrableOn M S.moves S.markov_moves hb hb hm hm hf hf

end ParticleReview
