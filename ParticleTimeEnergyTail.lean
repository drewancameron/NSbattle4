module

public import ParticleTimeEnergyConfine
public import ParticleTimeEnergyCut
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # An exponential time cutoff from the prior and a regional volume

If a single starting point is in the initial ball, all subsequent
strict records fit the regional estimate while the energy stays low.
The all-label miss has probability at most exp(-N²). Both errors are
negligible after multiplication by the squared upper cutoff.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {ρ : ℝ} {E : Point d → ℝ}
    (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))

include hδ hr hρ

/-- For one fixed exponent the exceptional probability is smaller
than any fixed exponential in the population. -/
theorem firstHitTime_mesh_energy (h : MeshEnergy M E) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real
      {ω | exp (a*population n) < (stopIndex M.toSamplerData n ω (δ n):ℝ)} ≤
      exp (-(population n)^2) + population n * exp (-exp (population n)/(2*population n^2)) := by
  obtain ⟨B,hB,hc⟩ := firstHitTime_energy_confined M hδ hr hρ h.measurable h.ratio h.shell
  obtain ⟨F,hF,hS⟩ := h.region B hB
  obtain ⟨a,ha,hl⟩ := firstHitTime_mesh_cut M hδ hr hρ hF
  refine ⟨a,ha,?_⟩
  filter_upwards [time_energy_miss M,hc a ha,hS,hl] with n hm hc' hn hl'
  obtain ⟨S,hs,hf,hu,hcover⟩ := hn
  have hN : 2 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans (add_le_add hm
    ((measureReal_union_le ..).trans ((add_le_add hc' (hl' S hs hf hu)).trans ?_))))
  · intro ω hw
    by_cases hi : ∃ i, ‖ω.1 i‖ ≤ exp (population n)
    · by_cases he : ∃ j ≤ ⌊exp (a*population n)⌋₊, 3*exp (B*population n) < timeEnergyMax M E n ω j
      · exact Or.inr (Or.inl ⟨hw,he⟩)
      refine Or.inr (Or.inr ⟨hw,hi,?_⟩)
      rintro j hj i ⟨x,hx,hxy⟩
      exact hcover x _ hx hxy ((le_timeEnergyMax M E n ω j i).trans
        (le_of_not_gt fun hg => he ⟨j,hj,hg⟩))
    exact Or.inl hi
  · rw [← two_mul]
    exact mul_le_mul_of_nonneg_right hN (exp_pos _).le

omit hδ hr hρ in
private theorem energy_cost {c K : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K) :
    Tendsto (fun n => (timeMeshBound c K n)^2 *
      (exp (-(population n)^2) + population n * exp (-exp (population n)/(2*population n^2))))
        atTop (𝓝 0) := by
  have ht : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hr := timeMeshBound_mul_pow K (c := c) (r := fun n => exp (-population n))
    (fun n => (exp_pos _).le) (by
      simpa only [Function.comp_def,neg_mul,one_mul] using
        ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*c) 1 one_pos).comp ht))
  have h := hr.add (time_free_decay c K hc hK)
  rw [zero_add] at h
  apply h.congr
  intro n
  rw [mul_add,← exp_nat_mul,show ((n+2:ℕ) : ℝ) = population n by simp [population],
    mul_neg,← sq]

theorem mesh_time_transfer_energy {A : Type*} [MeasurableSpace A] {Q : Measure A}
    [IsProbabilityMeasure Q] {Y : A → ℝ} {p : ℝ}
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hp : 0 < p) (hp' : p ≤ 1/2) (hpeak : p ≤ peakExponent M)
    (hw : TendstoInDistribution (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) atTop Y (runLaw M.toSamplerData) Q)
    (h : MeshEnergy M E) :
    TimeMoments (runLaw M.toSamplerData) (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) Q Y := by
  obtain ⟨K,hK,hfar⟩ := firstHitTime_mesh_far M hδ hr hρ
  obtain ⟨a,_,ha⟩ := firstHitTime_mesh_energy M hδ hr hρ h
  apply (time_moments_iff_window M hδ (mesh_tolerance_zero hρ) ht hp hp' hpeak hfar hw a).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (energy_cost (meshTieCost_pos M).le hK.le)
    (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  filter_upwards [ha] with n hn
  refine (time_volume_second_bound M hδ a K n _ (measurable_timeDelayWindow M δ t a _ n)
    Subset.rfl hp').trans (mul_le_mul_of_nonneg_left ((measureReal_mono ?_).trans hn) (sq_nonneg _))
  intro ω hw'
  refine lt_of_lt_of_le hw'.2.1 ?_
  have htime : t n + 2 < firstHitTime M (δ n) n ω := hw'.1
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hroot : sqrt (population n) ≤ population n :=
    sqrt_le_iff.mpr ⟨zero_le_one.trans hN,le_self_pow₀ hN (by decide)⟩
  rw [abs_of_nonpos (by linarith : t n - firstHitTime M (δ n) n ω ≤ 0)]
  refine (mul_le_mul hroot (by linarith [(ht n).1] :
    -(t n - firstHitTime M (δ n) n ω) ≤ firstHitTime M (δ n) n ω)
    (by linarith) (by linarith)).trans_eq ?_
  exact mul_div_cancel₀ _ (by linarith : population n ≠ 0)

end ParticleReview.Shrinking
