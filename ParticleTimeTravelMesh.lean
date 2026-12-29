module

public import ParticleTimeEnergyRadiusMesh
import ParticleTimeFreePower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Positive mesh moments from a bound in terms of initial radii

One exponential factor times one plus the largest initial radius
suffices to control both endpoint laws. The travel estimate concerns
the strict hit on the original uncapped row.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {x : Point d} {ρ : ℝ}

/-- The number of births is at most exp(DN) times one plus the largest
initial radius, outside a set of probability at most exp(-N²). -/
def MeshTravelBound (δ : ℕ → ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
    exp (D * population n) * (1 + timeEnergyMax M (fun x => ‖x‖) n ω 0) <
      (stopIndex M.toSamplerData n ω (δ n):ℝ)} ≤ exp (-(population n)^2)

private theorem travel_cost (c K : ℝ) :
    Tendsto (fun n => (timeMeshBound c K n)^2 * exp (-(population n)^2)) atTop (𝓝 0) := by
  have ht : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hr := timeMeshBound_mul_pow K (c := c) (r := fun n => exp (-population n))
    (fun n => (exp_pos _).le) (by
      simpa only [Function.comp_def,neg_mul,one_mul] using
        ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*c) 1 one_pos).comp ht))
  apply hr.congr
  intro n
  rw [← exp_nat_mul,show ((n+2:ℕ) : ℝ) = population n by simp [population],mul_neg,← sq]

variable (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
  (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hδ hr hρ ht

/-- The radius test needs just the one factor furnished by the travel bound. -/
theorem mesh_time_transfer_travel {A : Type*} [MeasurableSpace A] {Q : Measure A}
    [IsProbabilityMeasure Q] {Y : A → ℝ} {p : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1/2) (hpeak : p ≤ peakExponent M)
    (hw : TendstoInDistribution (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) atTop Y (runLaw M.toSamplerData) Q)
    (h : MeshTravelBound M δ) :
    TimeMoments (runLaw M.toSamplerData) (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) Q Y := by
  obtain ⟨D,_,hD⟩ := h
  apply (mesh_time_remote_iff M hδ hr hρ ht hp hp' hpeak hw).mpr
  intro a K _ _
  apply (time_radius_window_iff M hδ t p a K D).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (travel_cost (meshTieCost M) K)
    (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  filter_upwards [hD,time_scale_le hp'] with n hn hs
  refine (time_volume_second_bound M hδ a K n _ (measurable_timeRadiusWindow M δ t p a K D n)
    (fun _ he => he.1.1) hp').trans
      (mul_le_mul_of_nonneg_left ((measureReal_mono ?_).trans hn) (sq_nonneg _))
  intro ω he
  have he' : exp (D * population n) * (1 + timeEnergyMax M (fun x => ‖x‖) n ω 0) <
      |(population n)^p * (t n - firstHitTime M (δ n) n ω)| := he.2
  refine he'.trans_le ?_
  have htime : t n + 2 < firstHitTime M (δ n) n ω := he.1.1.1
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hroot : sqrt (population n) ≤ population n :=
    sqrt_le_iff.mpr ⟨zero_le_one.trans hN,le_self_pow₀ hN (by decide)⟩
  rw [abs_mul,abs_of_nonneg hs.1,abs_of_nonpos (by linarith : t n - firstHitTime M (δ n) n ω ≤ 0)]
  refine (mul_le_mul (hs.2.trans hroot) (by linarith [(ht n).1] :
    -(t n - firstHitTime M (δ n) n ω) ≤ firstHitTime M (δ n) n ω)
    (by linarith) (by linarith)).trans_eq ?_
  exact mul_div_cancel₀ _ (by linarith : population n ≠ 0)

include hx in
theorem mesh_time_moments_of_travel (hdim : 4*M.b ≤ (d:ℝ)) (h : MeshTravelBound M δ) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : peakExponent M ≤ 1/2 := (div_le_iff₀ hd).mpr (by linarith only [hdim])
  exact mesh_time_transfer_travel M hδ hr hρ ht (peakExponent_pos M) hp le_rfl
    (mesh_time_law M hx hδ hr hρ ht hdim) h

theorem mesh_time_gaussian_moments_of_travel (hlt : (d:ℝ) < 4*M.b) (h : MeshTravelBound M δ) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) id := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : 1/2 ≤ peakExponent M := (le_div_iff₀ hd).mpr (by linarith only [hlt])
  simp only [sqrt_eq_rpow]
  exact mesh_time_transfer_travel M hδ hr hρ ht (by norm_num) le_rfl hp
    (by simpa only [sqrt_eq_rpow] using shrinking_time_raw M hlt hδ (mesh_tolerance_zero hρ) ht) h

include hx in
theorem mesh_time_bias_variance_of_travel (hdim : 4*M.b ≤ (d:ℝ)) (h : MeshTravelBound M δ) :
    let A := (meshRankLaw M (meshMass_pos M hr) (peakExponent_pos M) : Measure ℝ)
    let K := fun n => firstHitTime M (δ n) n
    (∀ᶠ n in atTop, MemLp (K n) 2 (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => (population n)^peakExponent M *
      (t n - ∫ ω, K n ω ∂runLaw M.toSamplerData n)) atTop
        (𝓝 (meshPeakCoefficient M x *
          ((∫ a, a ∂A) - (ρ*M.evidence)^(peakExponent M) / (peakExponent M + 1)))) ∧
    Tendsto (fun n => ((population n)^peakExponent M)^2 *
      variance (K n) (runLaw M.toSamplerData n)) atTop
        (𝓝 ((meshPeakCoefficient M x)^2 * variance id A +
          if (d:ℝ) = 4*M.b then lateVariance M / M.evidence^2 else 0)) :=
  mesh_time_scale_of_delay M hx hδ hr hρ ht hdim
    ((mesh_time_moments_iff M hx hδ hr hρ ht hdim).mp
      (mesh_time_moments_of_travel M hx hδ hr hρ ht hdim h))

end ParticleReview.Shrinking
