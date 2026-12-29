module

public import ParticleTimeEnergyTail
public import ParticleTimeEnergyLinear
public import ParticleTimeEnergyCoordinate
public import ParticleTimeEnergyAxis

/-! # Positive mesh time moments for unrestricted potentials with a prior energy

A quadratic prior energy allows any invertible affine change of
coordinates. The prior need only satisfy an uphill ratio bound.
A second application uses energy in one coordinate and allows a
polynomial prior tail in the other coordinate.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {x : Point d} {ρ : ℝ} {E : Point d → ℝ}

theorem meshEnergyRatio_of_density (E : Point d → ℝ) {c : ℝ} (_hc : 0 < c)
    (h : ∀ y, M.p y = c * exp (-E y)) : MeshEnergyRatio M E := by
  refine ⟨1,0,zero_le_one,le_rfl,fun y z _ => ?_⟩
  rw [h,h,rpow_zero,one_mul,one_mul,mul_assoc,← exp_add]
  exact le_of_eq (by congr 2; ring)

/-- There is no additional hypothesis on the likelihood potential. -/
theorem meshEnergy_linear (L : Point d ≃L[ℝ] Point d) (z : Point d)
    (hp : MeshEnergyRatio M (fun y => ‖L (y-z)‖^2)) :
    MeshEnergy M (fun y => ‖L (y-z)‖^2) :=
  meshEnergy_of_growth M (by fun_prop) hp (time_energy_linear_shell M L z)
    (time_energy_linear_growth L z)

theorem meshEnergy_gaussian (L : Point d ≃L[ℝ] Point d) (z : Point d)
    {c : ℝ} (hc : 0 < c) (hp : ∀ y, M.p y = c * exp (-‖L (y-z)‖^2)) :
    MeshEnergy M (fun y => ‖L (y-z)‖^2) :=
  meshEnergy_linear M L z (meshEnergyRatio_of_density M _ hc hp)

set_option maxHeartbeats 600000 in
/-- A prior with polynomial tails in the direction of arbitrary extra
growth of the potential and Gaussian decay in the other direction. -/
theorem meshEnergy_axis (M : Model 2) {c : ℝ} (hc : 0 < c)
    (hp : ∀ y, M.p y = c * (1+(y 0)^2)^(-2:ℤ) * exp (-(y 1)^2))
    {F : ℝ → ℝ} (hF : MonotoneOn F (Ici 0))
    (hV : ∀ y : Point 2, M.V y = ‖y‖^2 + F ((y 0)^2)) :
    MeshEnergy M (fun y => (y 1)^2) := by
  let f : Point 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hf : f ≠ 0 := by
    intro h
    have hz := DFunLike.congr_fun h (EuclideanSpace.single (1 : Fin 2) (1:ℝ))
    simp [f] at hz
  have hs : MeshEnergyShell M (fun y => (y 1)^2) := by
    change MeshEnergyShell M (fun y => (f y)^2)
    exact time_energy_coordinate_shell M hf
  refine ⟨f.measurable.pow_const (2:ℕ),?_,hs,meshEnergyRegion_axis M hF hV⟩
  exact ⟨4,4,by norm_num,by norm_num,fun y z _ => energy_weight_example M hc hp y z⟩

variable (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
  (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hδ hr hρ ht

theorem mesh_time_gaussian_moments_of_energy (hdim : (d:ℝ) < 4*M.b) (h : MeshEnergy M E) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) id := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : 1/2 ≤ peakExponent M := (le_div_iff₀ hd).mpr (by linarith only [hdim])
  simp only [sqrt_eq_rpow]
  exact mesh_time_transfer_energy M hδ hr hρ ht (by norm_num) le_rfl hp
    (by simpa only [sqrt_eq_rpow] using shrinking_time_raw M hdim hδ (mesh_tolerance_zero hρ) ht) h

variable (hdim : 4*M.b ≤ (d:ℝ))
include hx hdim

theorem mesh_time_moments_of_energy (h : MeshEnergy M E) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : peakExponent M ≤ 1/2 := (div_le_iff₀ hd).mpr (by linarith only [hdim])
  exact mesh_time_transfer_energy M hδ hr hρ ht (peakExponent_pos M) hp le_rfl
    (mesh_time_law M hx hδ hr hρ ht hdim) h

theorem mesh_time_bias_variance_of_energy (h : MeshEnergy M E) :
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
      (mesh_time_moments_of_energy M hx hδ hr hρ ht hdim h))

end ParticleReview.Shrinking
