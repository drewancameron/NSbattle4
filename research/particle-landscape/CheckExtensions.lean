-- From the project root, run lake env lean research/particle-landscape/CheckExtensions.lean
import ParticleExtensions

open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Matrix.Norms.Elementwise
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {H b : ℝ}

section TimeEnergy
open ParticleReview.Shrinking
open scoped Topology
variable (M : Model d) {δ t : ℕ → ℝ} {ρ : ℝ} {x : Point d}
  (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
  (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
  (hdim : 4*M.b ≤ (d:ℝ))

variable {E : Point d → ℝ}

-- The travel estimate used here is proved by mesh_travel_bound below.
include hδ hr hρ ht hx hdim in
example (h : MeshTravelBound M δ) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id :=
  mesh_time_moments_of_travel M hx hδ hr hρ ht hdim h

include hδ hr hρ ht in
example (hlt : (d:ℝ) < 4*M.b) (h : MeshTravelBound M δ) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => Real.sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) id :=
  mesh_time_gaussian_moments_of_travel M hδ hr hρ ht hlt h

include hδ hr hρ ht hx hdim in
example (h : MeshTravelBound M δ) :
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
  mesh_time_bias_variance_of_travel M hx hδ hr hρ ht hdim h

-- The restriction to times far beyond the initial radius uses Model alone.
include hδ hr hρ ht hx hdim in
example : TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id ↔
    ∀ a K u : ℝ, 0 < a → 0 < K → 0 < u →
      Tendsto (fun n => ∫ ω, ((timeRadiusWindow M δ t (peakExponent M) a K u n).indicator (fun w =>
        (population n)^peakExponent M * (t n - firstHitTime M (δ n) n w)) ω)^2
          ∂runLaw M.toSamplerData n) atTop (𝓝 0) :=
  mesh_time_moments_iff_radius M hx hδ hr hρ ht hdim

include hδ hr hρ ht in
example (hlt : (d:ℝ) < 4*M.b) : TimeMoments (runLaw M.toSamplerData)
      (fun n ω => Real.sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) id ↔
    ∀ a K u : ℝ, 0 < a → 0 < K → 0 < u →
      Tendsto (fun n => ∫ ω, ((timeRadiusWindow M δ t (1/2) a K u n).indicator (fun w =>
        Real.sqrt (population n) * (t n - firstHitTime M (δ n) n w)) ω)^2
          ∂runLaw M.toSamplerData n) atTop (𝓝 0) :=
  mesh_time_gaussian_moments_iff_radius M hδ hr hρ ht hlt

include hδ hr hρ in
example (hm : Measurable E) (hp : MeshEnergyRatio M E) (hs : MeshEnergyShell M E) :
    ∃ B : ℝ, 0 < B ∧ ∀ a : ℝ, 0 < a → ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω |
        Real.exp (a*population n) < (stopIndex M.toSamplerData n ω (δ n):ℝ) ∧
        ∃ j ≤ ⌊Real.exp (a*population n)⌋₊, 3*Real.exp (B*population n) < timeEnergyMax M E n ω j} ≤
          Real.exp (-(Real.exp (population n)) / (2 * population n^2)) :=
  firstHitTime_energy_confined M hδ hr hρ hm hp hs

include hδ hr hρ in
example (h : MeshEnergy M E) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real
      {ω | Real.exp (a*population n) < (stopIndex M.toSamplerData n ω (δ n):ℝ)} ≤
      Real.exp (-(population n)^2) +
        population n * Real.exp (-Real.exp (population n)/(2*population n^2)) :=
  firstHitTime_mesh_energy M hδ hr hρ h

include hδ hr hρ ht hx hdim in
example (h : MeshEnergy M E) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id :=
  mesh_time_moments_of_energy M hx hδ hr hρ ht hdim h

include hδ hr hρ ht in
example (hlt : (d:ℝ) < 4*M.b) (h : MeshEnergy M E) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => Real.sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) id :=
  mesh_time_gaussian_moments_of_energy M hδ hr hρ ht hlt h

include hδ hr hρ ht hx hdim in
example (h : MeshEnergy M E) :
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
  mesh_time_bias_variance_of_energy M hx hδ hr hρ ht hdim h

-- These three tests on the prior work with every potential in Model.
example (hm : Measurable E) (hcv : ConvexOn ℝ univ E)
    (z : Point d) (hz : E z = 0) {A β : ℝ} (hA : 0 < A) (hb : 0 < β) (hβ : β < 1)
    (hg : ∀ y : Point d, ‖y-z‖ ≤ A * (max 1 (E y))^β) (hp : MeshEnergyRatio M E) :
    MeshEnergy M E :=
  meshEnergy_convex M hm hcv z hz hA hb hβ hg hp

example (hcv : ConvexOn ℝ univ E)
    (z : Point d) (hz : E z = 0) {A β : ℝ} (hA : 0 < A) (hb : 0 < β) (hβ : β < 1)
    (hg : ∀ y : Point d, ‖y-z‖ ≤ A * (max 1 (E y))^β)
    {c : ℝ} (hc : 0 < c) (hp : ∀ y, M.p y = c * Real.exp (-E y)) :
    MeshEnergy M E :=
  meshEnergy_log_concave M hcv z hz hA hb hβ hg hc hp

example (hcv : ConvexOn ℝ univ E)
    (z : Point d) (hz : E z = 0) {a : ℝ} (ha : 0 < a)
    (hg : ∀ y : Point d, a * ‖y-z‖^2 ≤ E y)
    {c : ℝ} (hc : 0 < c) (hp : ∀ y, M.p y = c * Real.exp (-E y)) :
    MeshEnergy M E :=
  meshEnergy_quadratic_lower M hcv z hz ha hg hc hp

example (L : Point d ≃L[ℝ] Point d) (z : Point d)
    (hp : MeshEnergyRatio M (fun y => ‖L (y-z)‖^2)) :
    MeshEnergy M (fun y => ‖L (y-z)‖^2) :=
  meshEnergy_linear M L z hp

include hδ hr hρ ht hx hdim in
example (L : Point d ≃L[ℝ] Point d) (z : Point d)
    {c : ℝ} (hc : 0 < c) (hp : ∀ y, M.p y = c * Real.exp (-‖L (y-z)‖^2)) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id :=
  mesh_time_moments_of_energy M hx hδ hr hρ ht hdim (meshEnergy_gaussian M L z hc hp)

-- In this example the energy controls just the second coordinate.
example (M : Model 2) {c : ℝ} (hc : 0 < c)
    (hp : ∀ y, M.p y = c * (1+(y 0)^2)^(-2:ℤ) * Real.exp (-(y 1)^2))
    {F : ℝ → ℝ} (hF : MonotoneOn F (Ici 0))
    (hV : ∀ y : Point 2, M.V y = ‖y‖^2 + F ((y 0)^2)) :
    MeshEnergy M (fun y => (y 1)^2) :=
  meshEnergy_axis M hc hp hF hV

end TimeEnergy

section TimeModel
open ParticleReview.Shrinking
open scoped Topology
variable (M : Model d) {δ t : ℕ → ℝ} {ρ : ℝ} {x : Point d}
  (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
  (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
  (hdim : 4*M.b ≤ (d:ℝ))

include hδ hr hρ in
example : MeshTravelBound M δ := mesh_travel_bound M hδ hr hρ

include hδ hr hρ in
example :
    ∃ (x : Point d) (t : ℕ → ℝ), M.V x = 0 ∧
      (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) ∧
      let X := fun n ω => (population n)^(min (1/2) (peakExponent M)) *
        (t n - firstHitTime M (δ n) n ω)
      let Q : Measure ℝ := if (d:ℝ) < 4*M.b then
          gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal
        else meshEndpointLaw M x hr
      ∃ _inst : IsProbabilityMeasure Q,
        TendstoInDistribution X atTop id (runLaw M.toSamplerData) Q ∧
        TimeMoments (runLaw M.toSamplerData) X Q id :=
  mesh_time_endpoint_model M hδ hr hρ

include hδ hr hρ ht hx hdim in
example :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id :=
  mesh_time_moments_model M hx hδ hr hρ ht hdim

include hδ hr hρ ht in
example (hlt : (d:ℝ) < 4*M.b) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => Real.sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) id :=
  mesh_time_gaussian_moments_model M hδ hr hρ ht hlt

include hδ hr hρ ht hx hdim in
example :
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
  mesh_time_bias_variance_model M hx hδ hr hρ ht hdim

include hδ hr hρ ht in
example (hlt : (d:ℝ) < 4*M.b) :
    let X := fun n => firstHitTime M (δ n) n
    let V := lateVariance M / M.evidence^2
    (∀ᶠ n in atTop, MemLp (X n) 2 (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => Real.sqrt (population n) *
      (t n - ∫ ω, X n ω ∂runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
    Tendsto (fun n => population n *
      ∫ ω, (t n - X n ω)^2 ∂runLaw M.toSamplerData n) atTop (𝓝 V) ∧
    Tendsto (fun n => population n *
      variance (X n) (runLaw M.toSamplerData n)) atTop (𝓝 V) :=
  mesh_time_gaussian_bias_variance_model M hδ hr hρ ht hlt

variable (hd : Tendsto δ atTop (𝓝 0)) (hlow : ∀ᶠ n in atTop, ρ ≤ population n * δ n)
  {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2) (hpeak : p ≤ peakExponent M)

include hδ hd hr hlow ht hp hp' hpeak in
example {A : Type*} [MeasurableSpace A] {Q : Measure A} [IsProbabilityMeasure Q]
    {Y : A → ℝ} (hw : TendstoInDistribution (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) atTop Y (runLaw M.toSamplerData) Q) :
    TimeMoments (runLaw M.toSamplerData) (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) Q Y :=
  above_time_transfer_model M hδ hd hr hlow ht hp hp' hpeak hw

include hδ hd hr hlow ht in
example (hlt : (d:ℝ) < 4*M.b) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => Real.sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) id :=
  above_time_gaussian_moments_model M hδ hd hr hlow ht hlt

include hδ hd ht in
example (hgt : 4*M.b < (d:ℝ)) (hbig : Tendsto (fun n => population n * δ n) atTop atTop) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^(peakExponent M) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 0) id :=
  above_time_vanish_model M hδ hd ht hgt hbig

include hδ hd hr hlow ht hp hp' hpeak

example {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ n, ∀ E : Set (Noise M.toSamplerData n), MeasurableSet E →
      (∫ ω in E, ((population n)^p * (t n - firstHitTime M (δ n) n ω))^2
        ∂runLaw M.toSamplerData n) ≤ ε + D * (runLaw M.toSamplerData n).real E :=
  above_time_uniform_model M hδ hd hr hlow ht hp hp' hpeak he

example (E : ∀ n, Set (Noise M.toSamplerData n))
    (hE : ∀ n, MeasurableSet (E n))
    (hv : Tendsto (fun n => runLaw M.toSamplerData n (E n)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω in E n,
      ((population n)^p * (t n - firstHitTime M (δ n) n ω))^2 ∂runLaw M.toSamplerData n)
      atTop (𝓝 0) :=
  above_time_rare_model M hδ hd hr hlow ht hp hp' hpeak E hE hv

example :
    NegligibleDelay M δ t (fun n => (population n)^p) :=
  above_time_delay_model M hδ hd hr hlow ht hp hp' hpeak

end TimeModel

section TimeVolume
open ParticleReview.Shrinking
open scoped Topology
variable (M : Model d) {δ t : ℕ → ℝ} {ρ : ℝ} {x : Point d}
  (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
  (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
  (hdim : 4*M.b ≤ (d:ℝ))

-- Both bounds are for the unmodified run, with no prior tail hypothesis.
include hδ hr hρ in
example : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ y : ℝ,
    timeMeshBound (M.T * Real.log 2) K n ≤ y →
    (runLaw M.toSamplerData n).real {ω | y ≤ (stopIndex M.toSamplerData n ω (δ n):ℝ)}
      ≤ 1/y^3 :=
  firstHitTime_mesh_far M hδ hr hρ

include hδ hr hρ in
example : ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
    (runLaw M.toSamplerData n).real {ω | bestVolume M n ω 0 ≤ Real.exp (population n) ∧
      Real.exp (a*population n) < (stopIndex M.toSamplerData n ω (δ n):ℝ)} ≤
        Real.exp (-(Real.exp (population n)) / (2 * population n^2)) :=
  firstHitTime_mesh_volume M hδ hr hρ

include hδ hr hρ ht hx hdim in
example : ∃ a K : ℝ, 0 < a ∧ 0 < K ∧
    (TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id ↔
      Tendsto (fun n => ∫ ω, ((timeVolumeWindow M δ t a K n).indicator (fun w =>
        (population n)^peakExponent M * (t n - firstHitTime M (δ n) n w)) ω)^2
          ∂runLaw M.toSamplerData n) atTop (𝓝 0)) :=
  mesh_time_moments_iff_volume_window M hx hδ hr hρ ht hdim

-- Count strict record births outside any prescribed region.
include hδ hr hρ in
example : ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, ∀ S : Set (Point d), MeasurableSet S →
    volume S ≠ ⊤ → volume.real S ≤ Real.exp (population n)/2 →
    (runLaw M.toSamplerData n).real {ω |
      Real.exp (a*population n) < (stopIndex M.toSamplerData n ω (δ n):ℝ) ∧
      regionRecords M S n ω ⌊Real.exp (a*population n)⌋₊ ≤ Real.exp (population n)/2} ≤
        Real.exp (-(Real.exp (population n)) / (2 * population n^2)) :=
  firstHitTime_mesh_region M hδ hr hρ

include hδ hr hρ ht hx hdim in
example : TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id ↔
    ∀ a K : ℝ, 0 < a → 0 < K →
      Tendsto (fun n => ∫ ω, ((timeRemoteWindow M δ t a K n).indicator (fun w =>
        (population n)^peakExponent M * (t n - firstHitTime M (δ n) n w)) ω)^2
          ∂runLaw M.toSamplerData n) atTop (𝓝 0) :=
  mesh_time_moments_iff_remote M hx hδ hr hρ ht hdim

include hδ hr hρ ht in
example (hlt : (d:ℝ) < 4*M.b) : TimeMoments (runLaw M.toSamplerData)
      (fun n ω => Real.sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) id ↔
    ∀ a K : ℝ, 0 < a → 0 < K →
      Tendsto (fun n => ∫ ω, ((timeRemoteWindow M δ t a K n).indicator (fun w =>
        Real.sqrt (population n) * (t n - firstHitTime M (δ n) n w)) ω)^2
          ∂runLaw M.toSamplerData n) atTop (𝓝 0) :=
  mesh_time_gaussian_moments_iff_remote M hδ hr hρ ht hlt

-- No growth condition on the radial profile and no symmetry of the prior.
include hδ hr hρ ht hx hdim in
example (h : ∀ y z, ‖y-x‖ ≤ ‖z-x‖ → M.V y ≤ M.V z) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id :=
  mesh_time_moments_radial M hx hδ hr hρ ht hdim h

include hδ hr hρ ht in
example (hlt : (d:ℝ) < 4*M.b) (h : ∀ y z, ‖y-x‖ ≤ ‖z-x‖ → M.V y ≤ M.V z) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => Real.sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) id :=
  mesh_time_gaussian_moments_radial M hδ hr hρ ht hlt h

example {k : ℝ} (hk : 0 < k) (h : ∀ y z, M.V y < M.V z → ‖y-x‖ ≤ k * ‖z-x‖) :
    MeshTimeTail M :=
  meshTimeTail_of_eccentricity M hk h

example (h : ∃ C s : ℝ, 0 < C ∧ 0 < s ∧ ∀ y, timeVolume M y ≤ C*(1+‖y‖^2)^s) :
    MeshTimeTail M :=
  meshTimeTail_of_growth M h

example (h : Integrable (fun y => (Real.log (1+timeVolume M y))^(2 * meshTieCost M)) M.prior) :
    MeshTimeTail M :=
  meshTimeTail_of_log_volume M h

include hδ hr hρ ht hx hdim in
example (h : Integrable (fun y => (Real.log (1+|Real.log (M.likelihood y)|))^
    (2 * meshTieCost M)) M.prior) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id :=
  mesh_time_moments_of_tail M hx hδ hr hρ ht hdim (meshTimeTail_of_double_log M h)

include hδ hr hρ ht in
example (hlt : (d:ℝ) < 4*M.b) (h : MeshTimeTail M) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => Real.sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) id :=
  mesh_time_gaussian_moments_of_tail M hδ hr hρ ht hlt h

include hδ hr hρ ht hx hdim in
example (h : MeshTimeTail M) :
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
  mesh_time_bias_variance_of_tail M hx hδ hr hρ ht hdim h

end TimeVolume

section TimeCounterexample
open ParticleReview.Shrinking
open scoped Topology
variable (M : Model d) {δ t : ℕ → ℝ} {ρ : ℝ} {x : Point d}
  (hlog : PriorLogSqrtTail M)
  (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
  (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
  (hdim : 4*M.b ≤ (d:ℝ))

example (hp : PriorLogTail M) : PriorLogSqrtTail M :=
  priorLogSqrtTail_of_priorLogTail M hp

-- The constant in the block estimate is independent of the row and tolerance.
example : ∃ b ∈ Ioc (0:ℝ) 1, ∀ (n : ℕ) {u : ℝ}, 0 < u → ∀ j : ℕ,
    let l := n+2+(n+2)+holdLength n u+1
    (runLaw M.toSamplerData n).real {ω | j*l < stopIndex M.toSamplerData n ω u} ≤
      (1 - (b / population n)^(n+2+(n+2)+1)*b^(holdLength n u))^j :=
  firstHitTime_geometric M

-- Finite moments on every row at any positive tolerance.
example {u : ℝ} (hu : 0 < u) (n p : ℕ) :
    MemLp (firstHitTime M u n) p (runLaw M.toSamplerData n) :=
  firstHitTime_memLp M hu n p

example {u q : ℝ} (hu : 0 < u) (n : ℕ) (a : ℝ) (hq : 0 < q) :
    Integrable (fun ω => |firstHitTime M u n ω - a| ^ q) (runLaw M.toSamplerData n) :=
  firstHitTime_abs_integrable M hu n a hq

include hx hδ hr hρ ht hdim in
example :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id ↔
      Tendsto (fun n => ∫ ω, ((timeDelayEvent M δ t n).indicator (fun w =>
        (population n)^peakExponent M * (t n - firstHitTime M (δ n) n w)) ω)^2
          ∂runLaw M.toSamplerData n) atTop (𝓝 0) :=
  mesh_time_moments_iff_integral M hx hδ hr hρ ht hdim

include hx hδ hr hρ ht hdim hlog in
example :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id :=
  mesh_time_moments_of_log_sqrt_tail M hx hδ hr hρ ht hdim hlog

include hx hδ hr hρ ht hdim hlog in
example :
    let V := variance id (meshEndpointLaw M x hr : Measure ℝ)
    0 < V ∧ Tendsto (fun n => ((population n)^peakExponent M)^2 *
      variance (firstHitTime M (δ n) n) (runLaw M.toSamplerData n)) atTop (𝓝 V) :=
  mesh_time_variance_of_log_sqrt_tail M hx hδ hr hρ ht hdim hlog

include hlog in
example : PriorDoubleLogTail M :=
  priorDoubleLogTail_of_priorLogSqrtTail M hlog

example (hi : ∀ p : ℝ, 0 < p → Integrable
    (fun x => (Real.log (1+|Real.log (M.likelihood x)|)) ^ p) M.prior) :
    PriorDoubleLogTail M := priorDoubleLogTail_of_moments M hi

variable (hdbl : PriorDoubleLogTail M)

include hδ hr hρ ht hdbl in
example (hlt : (d:ℝ) < 4*M.b) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => Real.sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) id :=
  mesh_time_gaussian_moments_of_double_log M hδ hr hρ ht hlt hdbl

include hx hδ hr hρ ht hdim hdbl in
example :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id :=
  mesh_time_moments_of_double_log M hx hδ hr hρ ht hdim hdbl

include hx hδ hr hρ ht hdim hdbl in
example :
    let V := variance id (meshEndpointLaw M x hr : Measure ℝ)
    0 < V ∧ Tendsto (fun n => ((population n)^peakExponent M)^2 *
      variance (firstHitTime M (δ n) n) (runLaw M.toSamplerData n)) atTop (𝓝 V) :=
  mesh_time_variance_of_double_log M hx hδ hr hρ ht hdim hdbl

include hx hδ hr hρ ht hdim hdbl in
example :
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
  mesh_time_bias_variance_of_double_log M hx hδ hr hρ ht hdim hdbl

include hδ hr hρ ht hdbl in
example :
    CubicTail (runLaw M.toSamplerData) (fun n ω =>
      |(timeDelayEvent M δ t n).indicator (fun w =>
        Real.sqrt (population n) * (t n - firstHitTime M (δ n) n w)) ω|) :=
  mesh_time_delay_tail M hδ hr hρ ht hdbl

example : Tendsto (fun n => population n * trapTolerance n) atTop (𝓝 0) :=
  trapTolerance_submesh

variable {k : ℕ} (hk : 0 < k)
example : PriorLogSqrtTail (trapFamily hk) ∧
    ¬PriorLogTail (trapFamily hk) :=
  ⟨trapFamily_log_tail hk,trapFamily_not_priorLogTail hk⟩

-- Every finite integer moment exists, but the unscaled variance diverges.
example :
    let D := trapFamily hk
    let P := runLaw D.toSamplerData
    let X := fun n => firstHitTime D (trapTolerance n) n
    (∀ n p : ℕ, MemLp (X n) p (P n)) ∧
    Tendsto (fun n => variance (X n) (P n)) atTop atTop := by
  obtain ⟨_,_,_,_,hi,hv,_⟩ := trapFamily_law hk
  exact ⟨hi,hv⟩

example (q : ℝ) (hq : 0 < q) (a : ℕ → ℝ) :
    let D := trapFamily hk
    let X := fun n => firstHitTime D (trapTolerance n) n
    Tendsto (fun n => ∫ ω, |X n ω - a n| ^ q ∂runLaw D.toSamplerData n) atTop atTop := by
  obtain ⟨_,_,_,_,_,_,hm⟩ := trapFamily_law hk
  exact (hm q hq a).2

-- The Gaussian limit at the exact fluid time is nondegenerate for every k.
example :
    let D := trapFamily hk
    0 < lateVariance D / D.evidence^2 ∧ ∃ t : ℕ → ℝ,
      (∀ n, 0 < t n ∧ remainderCentre D (t n) = trapTolerance n * deadCentre D (t n)) ∧
      TendstoInDistribution (fun n ω => Real.sqrt (population n) *
        (t n - firstHitTime D (trapTolerance n) n ω))
        atTop id (runLaw D.toSamplerData) (gaussianReal 0 (lateVariance D / D.evidence^2).toNNReal) := by
  obtain ⟨t,he,hw,hv,_⟩ := trapFamily_law hk
  exact ⟨hv,t,he,hw⟩

-- With the same model, a positive limiting ratio restores moment convergence.
include hδ hr hρ in
example (hk₂ : 2 ≤ k)
    (he : ∀ n, 0 < t n ∧ remainderCentre (trapFamily hk) (t n) =
      δ n * deadCentre (trapFamily hk) (t n)) :
    let D := trapFamily hk
    ¬PriorLogTail D ∧ TimeMoments (runLaw D.toSamplerData)
      (fun n ω => (population n)^peakExponent D * (t n - firstHitTime D (δ n) n ω))
      (meshEndpointLaw D 0 hr : Measure ℝ) id :=
  trapFamily_mesh hk hk₂ hδ hr hρ he

include hδ hr hρ in
example (hk₂ : 2 ≤ k)
    (he : ∀ n, 0 < t n ∧ remainderCentre (trapFamily hk) (t n) =
      δ n * deadCentre (trapFamily hk) (t n)) :
    let D := trapFamily hk
    let V := variance id (meshEndpointLaw D 0 hr : Measure ℝ)
    0 < V ∧ Tendsto (fun n => ((population n)^peakExponent D)^2 *
      variance (firstHitTime D (δ n) n) (runLaw D.toSamplerData n)) atTop (𝓝 V) :=
  trapFamily_mesh_variance hk hk₂ hδ hr hρ he

-- Both branches supply a common exact crossing for the time moments.
include hδ hr hρ in
example (hk₂ : 2 ≤ k) :
    let D := trapFamily hk
    ∃ t : ℕ → ℝ,
      (∀ n, 0 < t n ∧ remainderCentre D (t n) = δ n * deadCentre D (t n)) ∧
      TimeMoments (runLaw D.toSamplerData)
        (fun n ω => (population n)^peakExponent D * (t n - firstHitTime D (δ n) n ω))
        (meshEndpointLaw D 0 hr : Measure ℝ) id := by
  obtain ⟨t,he,_,hm⟩ := trapFamily_mesh_endpoint hk hk₂ hδ hr hρ
  exact ⟨t,he,hm⟩

include hδ hr hρ in
example :
    let D := trapFamily Nat.one_pos
    ∃ t : ℕ → ℝ,
      (∀ n, 0 < t n ∧ remainderCentre D (t n) = δ n * deadCentre D (t n)) ∧
      TimeMoments (runLaw D.toSamplerData)
        (fun n ω => Real.sqrt (population n) * (t n - firstHitTime D (δ n) n ω))
        (gaussianReal 0 (lateVariance D / D.evidence^2).toNNReal) id :=
  trapFamily_one_mesh hδ hr hρ

end TimeCounterexample

section ActualTime
open ParticleReview.Shrinking
open scoped Topology
variable (M : Model d) {x : Point d} {δ t : ℕ → ℝ} {ρ j : ℝ}
  (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
  (hr : 0 < ρ) (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
  (hdim : 4*M.b ≤ (d:ℝ)) (hlog : PriorLogTail M)

-- The existing second moment of the prior suffices under polynomial growth.
example {A s : ℝ} (hA : 0 < A) (hs : 0 < s)
    (hg : ∀ x, M.V x ≤ A * (1 + ‖x‖^2)^s) : PriorLogTail M :=
  priorLogTail_of_growth M hA hs hg

-- No prior tail hypothesis enters the support theorem.
example {p u : ℝ} (hu : 0 < u) (hp : 0 < p) (B : ℝ) :
    0 < (meshRankLaw M hu hp : Measure ℝ) (Ioi B) :=
  meshRankLaw_unbounded M hu hp B

include hx hδ ht hr hρ hdim in
example :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id ↔
        NegligibleDelay M δ t (fun n => (population n)^peakExponent M) :=
  mesh_time_moments_iff M hx hδ hr hρ ht hdim

-- Scaled mean squared error about the exact crossing under any positive log moment.
include hx hδ ht hr hρ hdim in
example {s : ℝ} (hs : 0 < s) (hi : Integrable (fun x => |Real.log (M.likelihood x)|^s) M.prior) :
    Tendsto (fun n => ∫ ω, ((population n)^peakExponent M *
      (t n - firstHitTime M (δ n) n ω))^2 ∂runLaw M.toSamplerData n) atTop
        (𝓝 (∫ z, z^2 ∂(meshEndpointLaw M x hr : Measure ℝ))) :=
  (mesh_time_moments M hx hδ hr hρ ht hdim (priorLogTail_of_moment M hs hi)).2.2.2.1

include hx hr hdim hlog in
example (he : ∀ n, 0 < t n ∧
    remainderCentre M (t n) = ρ / population n * deadCentre M (t n)) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M *
        (t n - firstHitTime M (ρ / population n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id :=
  mesh_time_exact_moments M hx hr hdim hlog he

include hx hδ ht hr hρ hdim hlog in
example :
    let V := variance id (meshEndpointLaw M x hr : Measure ℝ)
    0 < V ∧ Tendsto (fun n => ((population n)^peakExponent M)^2 *
      variance (firstHitTime M (δ n) n) (runLaw M.toSamplerData n)) atTop (𝓝 V) :=
  mesh_time_variance M hx hδ hr hρ ht hdim hlog

include hx hδ ht hr hρ hdim hlog in
example :
    let A := (meshRankLaw M (meshMass_pos M hr) (peakExponent_pos M) : Measure ℝ)
    Tendsto (fun n => (population n)^peakExponent M *
      (t n - ∫ ω, firstHitTime M (δ n) n ω ∂runLaw M.toSamplerData n)) atTop
        (𝓝 (meshPeakCoefficient M x *
          ((∫ a, a ∂A) - (ρ*M.evidence)^(peakExponent M) / (peakExponent M + 1)))) :=
  (mesh_time_bias_variance M hx hδ hr hρ ht hdim hlog).2.1

include hx hδ ht hlog in
example (hz : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (hj : Tendsto (occupancyTimeRatio M δ) atTop (𝓝 j)) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => Real.sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      (fineJointLaw M x (meshPeakCoefficient M x) (peakExponent M))
      (fun z => j*z.1 + z.2 / M.evidence) :=
  submesh_time_moments M hx hδ hz ht hj hlog

-- A diverging ratio is possible only above the critical dimension.
include hx hδ ht hlog in
example (hz : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (hj : Tendsto (occupancyTimeRatio M δ) atTop atTop) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n * occupancyScale n (δ n))^peakExponent M *
        (t n - firstHitTime M (δ n) n ω))
      (finePowerLaw (fineRate_pos M x) (meshPeakCoefficient M x) (peakExponent M)) id :=
  submesh_time_peak_moments M hx hδ hz ht hj hlog

include hδ ht hlog in
example (hd : Tendsto δ atTop (𝓝 0)) (hdim' : (d:ℝ) < 4*M.b) :
    Tendsto (fun n => population n * variance (firstHitTime M (δ n) n)
      (runLaw M.toSamplerData n)) atTop (𝓝 (lateVariance M / M.evidence^2)) :=
  (shrinking_time_moments M hδ hd ht hdim' hlog).2.2.2

-- Recover the variance about the row mean from the joint limit.
include hx hδ ht hlog in
example (hz : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (hj : Tendsto (occupancyTimeRatio M δ) atTop (𝓝 j)) :
    Tendsto (fun n => population n *
      variance (firstHitTime M (δ n) n) (runLaw M.toSamplerData n)) atTop
        (𝓝 (variance (fun z : ℝ × ℝ => j*z.1 + z.2 / M.evidence)
          (fineJointLaw M x (meshPeakCoefficient M x) (peakExponent M)))) := by
  have hs (n : ℕ) : (Real.sqrt (population n))^2 = population n :=
    Real.sq_sqrt (by unfold population; positivity)
  simpa only [hs] using (TimeMoments.scale (X := fun n => firstHitTime M (δ n) n)
    (submesh_time_moments M hx hδ hz ht hj hlog)
    (fun _ => by unfold population; positivity)).2.2.2.2

end ActualTime

section AboveMesh
open ParticleReview.Shrinking
open scoped Topology NNReal
variable (M : Model d) {δ t w : ℕ → ℝ} {x : Point d} {A : ℕ → Set (Point d)} {τ : ℝ}
variable (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
  (hw : Tendsto w atTop atTop)
  (hw' : Tendsto (fun n => w n * bandWidth n (t n) / r (t n)) atTop (𝓝 0))

-- The centre is the exact fluid crossing rank.
include hδ hd hbig ht in
example {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      A * bandWidth n (t n) ≤
        |currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) - r (t n)|} ≤ η :=
  gaussian_cutoff_band M hδ hd hbig ht hη

-- The deficit is centered at the moving level itself, including at nonzero offsets.
include hx hδ hd hbig ht in
example {a : ℕ → ℝ} (ha : Tendsto (fun n => a n / r (t n)) atTop (𝓝 1)) :
    TendstoInDistribution (fun n ω =>
      (a n - gridTotal (.gaussian M) (rankMark M (a n)) n ω
        (stopIndex M.toSamplerData n ω (δ n))) / bandWidth n (t n))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 (rareCoefficient M x).toNNReal) :=
  gaussian_band_deficit M hx hδ hd hbig ht ha

include hx hδ hd hbig ht in
example (D : ℝ) :
    TendstoInDistribution (fun n ω =>
      (r (t n) + D * bandWidth n (t n) -
        gridTotal (.gaussian M) (rankMark M (r (t n) + D * bandWidth n (t n))) n ω
          (stopIndex M.toSamplerData n ω (δ n))) / bandWidth n (t n))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 (rareCoefficient M x).toNNReal) :=
  gaussian_band_test M hx hδ hd hbig ht D

-- This is one limit along the shrinking sequence. Its variance lies strictly between zero and two.
include hx hδ hd hbig ht in
example :
    rareCoefficient M x ∈ Ioo (0:ℝ) 2 ∧
    TendstoInDistribution (fun n ω =>
      (currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) - r (t n)) /
        bandWidth n (t n)) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 (rareCoefficient M x).toNNReal) :=
  ⟨rareCoefficient_mem_Ioo M x, gaussian_band_cutoff M hx hδ hd hbig ht⟩

include hx hδ hd hbig ht in
example (D : ℝ) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n * r (t n)) *
      (1 - liveMean M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n))
        (rankMark M (r (t n) + D * bandWidth n (t n)))))
      atTop (fun z => max 0 (z - D)) (runLaw M.toSamplerData)
      (gaussianReal 0 (rareCoefficient M x).toNNReal) :=
  gaussian_band_layer M hx hδ hd hbig ht D

-- These integrals use the uncapped hit on the original row, without conditioning.
include hx hδ hd hbig ht in
example {a : ℕ → ℝ} (ha : Tendsto (fun n => a n / r (t n)) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ ω, ((currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) -
        r (t n)) / bandWidth n (t n)) ^ 2 ∂runLaw M.toSamplerData n)
      atTop (𝓝 (rareCoefficient M x)) ∧
    Tendsto (fun n => ∫ ω, ((a n - gridTotal (.gaussian M) (rankMark M (a n)) n ω
        (stopIndex M.toSamplerData n ω (δ n))) / bandWidth n (t n)) ^ 2 ∂runLaw M.toSamplerData n)
      atTop (𝓝 (rareCoefficient M x)) :=
  gaussian_band_second_moments M hx hδ hd hbig ht ha

include hx hδ hd hbig ht in
example :
    Tendsto (fun n => ∫ ω, bandMax M δ t n ω ∂runLaw M.toSamplerData n) atTop (𝓝 0) ∧
    Tendsto (fun n => variance (bandMax M δ t n) (runLaw M.toSamplerData n))
      atTop (𝓝 (rareCoefficient M x)) :=
  let h := gaussian_band_max_moments M hx hδ hd hbig ht
  ⟨h.1, h.2.2⟩

include hx hδ hd hbig ht in
example (D : ℝ) :
    Tendsto (fun n => variance (fun ω => bandAt M δ t n ω D) (runLaw M.toSamplerData n))
      atTop (𝓝 (rareCoefficient M x)) :=
  (gaussian_band_deficit_moments M hx hδ hd hbig ht (band_offset_ratio M hδ hd hbig ht D)).2.2

include hx hδ hd hbig ht in
example {a : ℕ → ℝ} (ha : Tendsto (fun n => a n / r (t n)) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ ω, (bandDeficit M δ t n ω (a n) - bandMax M δ t n ω)^2
      ∂runLaw M.toSamplerData n) atTop (𝓝 0) :=
  gaussian_band_agreement_L2 M hx hδ hd hbig ht ha

include hx hδ hd hbig ht in
example (D : ℝ) :
    Tendsto (fun n => ∫ ω, bandAt M δ t n ω D * bandMax M δ t n ω ∂runLaw M.toSamplerData n)
      atTop (𝓝 (rareCoefficient M x)) :=
  gaussian_band_product M hx hδ hd hbig ht (band_offset_ratio M hδ hd hbig ht D)

include hx hδ hd hbig ht in
example {a b : ℕ → ℝ} (ha : Tendsto (fun n => a n / r (t n)) atTop (𝓝 1))
    (hb : Tendsto (fun n => b n / r (t n)) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ ω, bandDeficit M δ t n ω (a n) * bandDeficit M δ t n ω (b n)
      ∂runLaw M.toSamplerData n) atTop (𝓝 (rareCoefficient M x)) :=
  gaussian_band_deficit_product M hx hδ hd hbig ht ha hb

-- The maximum and all the deficits use one Gaussian draw.
include hx hδ hd hbig ht in
example {m : ℕ} {a : Fin m → ℕ → ℝ}
    (ha : ∀ i, Tendsto (fun n => a i n / r (t n)) atTop (𝓝 1)) :
    TendstoInDistribution (fun n ω =>
      (bandMax M δ t n ω, fun i => bandDeficit M δ t n ω (a i n))) atTop
      (fun z => (z, fun _ : Fin m => z)) (runLaw M.toSamplerData)
      (gaussianReal 0 (rareCoefficient M x).toNNReal) :=
  gaussian_band_joint M hx hδ hd hbig ht ha

include hx hδ hd hbig ht in
example {m : ℕ} (D : Fin m → ℝ) :
    TendstoInDistribution (fun n ω => (bandMax M δ t n ω, fun i => bandAt M δ t n ω (D i)))
      atTop (fun z => (z, fun _ : Fin m => z)) (runLaw M.toSamplerData)
      (gaussianReal 0 (rareCoefficient M x).toNNReal) :=
  gaussian_band_offsets M hx hδ hd hbig ht D

-- Include finitely many live layers together with the maximum and the deficits.
include hx hδ hd hbig ht in
example {m k : ℕ} {a : Fin m → ℕ → ℝ}
    (ha : ∀ i, Tendsto (fun n => a i n / r (t n)) atTop (𝓝 1)) (D : Fin k → ℝ) :
    TendstoInDistribution (fun n ω =>
      (bandMax M δ t n ω, (fun i => bandDeficit M δ t n ω (a i n)),
        fun j => bandLayer M δ t n ω (D j))) atTop
      (fun z => (z, (fun _ : Fin m => z), fun j => max 0 (z - D j))) (runLaw M.toSamplerData)
      (gaussianReal 0 (rareCoefficient M x).toNNReal) :=
  gaussian_band_joint_layers M hx hδ hd hbig ht ha D

include hx hδ hd hbig ht in
example {a : ℕ → ℝ} (ha : Tendsto (fun n => a n / r (t n)) atTop (𝓝 1))
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ε ≤ |bandDeficit M δ t n ω (a n) - bandMax M δ t n ω|}) atTop (𝓝 0) :=
  gaussian_band_deficit_close M hx hδ hd hbig ht ha ε he

-- A single exceptional event covers all offsets, including offsets selected from the run.
include hx hδ hd hbig ht in
example (B ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ∃ D ∈ Icc (-B) B,
      ε ≤ |bandAt M δ t n ω D - bandMax M δ t n ω|}) atTop (𝓝 0) :=
  gaussian_band_uniform M hx hδ hd hbig ht B ε he

include hx hδ hd hbig ht in
example (B ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ∃ D ∈ Icc (-B) B,
      ε ≤ |bandLayer M δ t n ω D - max 0 (bandMax M δ t n ω - D)|}) atTop (𝓝 0) :=
  gaussian_band_layers_uniform M hx hδ hd hbig ht B ε he

include hx hδ hd hbig ht in
example (B ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ∃ D ∈ Icc (-B) B,
      ε ≤ |bandLayer M δ t n ω (bandMax M δ t n ω + D) - max 0 (-D)|}) atTop (𝓝 0) :=
  gaussian_band_edge M hx hδ hd hbig ht B ε he

include hx hδ hd hbig ht in
example (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ε ≤
      |Real.sqrt (population n * r (t n)) * (1 - liveMean M.toSamplerData n ω
        (stopIndex M.toSamplerData n ω (δ n)) (rankMark M (currentMass M n ω
          (stopIndex M.toSamplerData n ω (δ n)))))|}) atTop (𝓝 0) :=
  gaussian_band_ties M hx hδ hd hbig ht ε he

include hx hδ hd hbig ht in
example (D : ℝ) : FinePrefix M (fun n => {ω | currentMass M n ω
    (stopIndex M.toSamplerData n ω (δ n)) < r (t n) + D * bandWidth n (t n)}) :=
  gaussian_band_prefix M hx hδ hd hbig ht D

include hx hδ hd hbig ht in
example (D : ℝ) (hτ : 0 < τ) :
    let F := (gaussianReal 0 (rareCoefficient M x).toNNReal).real (Iio D)
    Tendsto (fun n => bandAbsent M δ n (bandStrip M δ t (fun _ => D) τ n)) atTop
      (𝓝 (F + Real.exp (-(fineRate M x * τ)) * (1 - F))) :=
  gaussian_band_strip M hx hδ hd hbig ht D hτ

-- Conditional inversion uses the same atomless limit for every fixed offset.
include hδ hd ht in
example (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (h : ∀ D : ℝ, TendstoInDistribution (fun n ω =>
      (r (t n) + D * bandWidth n (t n) -
        gridTotal (.gaussian M) (rankMark M (r (t n) + D * bandWidth n (t n))) n ω
          (stopIndex M.toSamplerData n ω (δ n))) / bandWidth n (t n))
      atTop id (runLaw M.toSamplerData) ν) :
    TendstoInDistribution (fun n ω =>
      (currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) - r (t n)) /
        bandWidth n (t n)) atTop id (runLaw M.toSamplerData) ν :=
  band_cutoff_of_tests M hδ hd ht ν h

-- Approximate centering can fail by a diverging number of band widths.
include hx hδ hd hbig ht in
example (hp : peakExponent M < 1)
    (hsep : Tendsto (fun n => population n * (δ n)^(1+2*peakExponent M)) atTop atTop)
    (B : ℝ) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) -
        M.evidence * δ n ≤ B * bandWidth n (t n)}) atTop (𝓝 0) :=
  band_physical_shift_large M hx hδ hd hbig ht hp hsep B

-- The live fraction comparison holds at all strict levels at once.
include hδ hd ht in
example {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ∃ a : ℝ,
      let k := stopIndex M.toSamplerData n ω (δ n)
      ε ≤ |Real.sqrt (population n * r (t n)) *
          (1 - liveMean M.toSamplerData n ω k (rankMark M a)) -
        max 0 ((r (t n) - gridTotal (.gaussian M) (rankMark M a) n ω k) /
          bandWidth n (t n))|}) atTop (𝓝 0) :=
  band_fraction M hδ hd ht he

-- A single threshold in n covers all deterministic targets below twice the fluid rank.
include hx hδ hd hbig ht in
example {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ D : Set (Point d), MeasurableSet D →
      (∀ y ∈ D, M.mass y < 2*r (t n)) →
      |bandAvoid M δ n D - Real.exp (-(fineRate M x * bandBudget M δ n D))| < ε :=
  gaussian_band_avoid M hx hδ hd hbig ht he

-- The two exponential bounds apply to any deterministic Borel target.
include hx hδ hd hbig ht hw hw' in
example {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ D : Set (Point d), MeasurableSet D →
      Real.exp (-(fineRate M x * bandBudget M δ n (D ∩ {y | M.mass y <
        r (t n) + w n * bandWidth n (t n)}))) - ε ≤ bandAbsent M δ n D ∧
      bandAbsent M δ n D ≤ Real.exp (-(fineRate M x * bandBudget M δ n (D ∩ {y | M.mass y <
        r (t n) - w n * bandWidth n (t n)}))) + ε :=
  gaussian_band_miss M hx hδ hd hbig ht hw hw' he

-- The boundary budget can vanish even when the central budget oscillates.
include hx hδ hd hbig ht hw hw' in
example (hA : ∀ n, MeasurableSet (A n))
    (hgap : Tendsto (fun n =>
      bandBudget M δ n (bandSet M A (fun n => r (t n) + w n * bandWidth n (t n)) n) -
      bandBudget M δ n (bandSet M A (fun n => r (t n) - w n * bandWidth n (t n)) n))
        atTop (𝓝 0)) :
    ModePresent M δ A ↔ ModeLarge M δ (bandSet M A (fun n => r (t n))) :=
  gaussian_band_clear_iff M hx hδ hd hbig ht hw hw' hA hgap

-- Protected absence and the corrected evidence use the same stopping event.
include hx hδ hd hbig ht hw in
example (hA : ∀ n, MeasurableSet (A n))
    (hs : ∀ᶠ n in atTop, ∀ y ∈ A n, M.mass y < r (t n) - w n * bandWidth n (t n))
    (hτ : Tendsto (fun n => bandBudget M δ n (A n)) atTop (𝓝 τ)) (b : ℝ) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real
      ({ω | Real.sqrt (population n) *
      (normalizedRemainder M δ n ω - M.evidence) < b} ∩ {ω | ∀ i,
      live M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n)) i ∉ A n}))
      atTop (𝓝 (Real.exp (-(fineRate M x * τ)) *
        (gaussianReal 0 (lateVariance M).toNNReal).real (Iio b))) :=
  gaussian_band_absent_evidence M hx hδ hd hbig ht hw hA hs hτ b

-- Equal-volume strips agree on historical avoidance and differ on stopped absence.
include hx hδ hd hbig ht hw hw' in
example (hτ : 0 < τ) :
    let A := bandStrip M δ t (-w) τ
    let B := bandStrip M δ t w τ
    let p := Real.exp (-(fineRate M x * τ))
    (∀ᶠ n in atTop, bandBudget M δ n (A n) = τ ∧ bandBudget M δ n (B n) = τ) ∧
      Tendsto (fun n => bandAvoid M δ n (A n)) atTop (𝓝 p) ∧
      Tendsto (fun n => bandAvoid M δ n (B n)) atTop (𝓝 p) ∧
      Tendsto (fun n => bandAbsent M δ n (A n)) atTop (𝓝 p) ∧
      Tendsto (fun n => bandAbsent M δ n (B n)) atTop (𝓝 1) :=
  gaussian_band_strips M hx hδ hd hbig ht hw hw' hτ

-- At a fixed offset both the cutoff law and the prefix approximation are hypotheses.
include hx hδ hd hbig ht in
example (D : ℝ) (hτ : 0 < τ) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ν {D} = 0)
    (h : TendstoInDistribution (fun n ω =>
      (currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) - r (t n)) /
        bandWidth n (t n)) atTop id (runLaw M.toSamplerData) ν)
    (hE : FinePrefix M (fun n => {ω | currentMass M n ω
      (stopIndex M.toSamplerData n ω (δ n)) < r (t n) + D * bandWidth n (t n)})) :
    Tendsto (fun n => bandAbsent M δ n (bandStrip M δ t (fun _ => D) τ n)) atTop
      (𝓝 (ν.real (Iio D) + Real.exp (-(fineRate M x * τ)) * (1 - ν.real (Iio D)))) :=
  band_strip_of_cutoff M hx hδ hd hbig ht D hτ hν h hE

end AboveMesh

section BelowMesh
open ParticleReview.Shrinking
open scoped Topology NNReal
variable {δ t : ℕ → ℝ} {x : Point d} {a u p j B : ℝ} (M : Model d)
variable (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n)
  (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hx hδ hr in
example (ha : 0 < a) (hu : 0 < u) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      strictCount M (a / (population n * occupancyScale n (δ n))) n ω
        ⌊population n * occupancyScale n (δ n) * u⌋₊ = 0})
      atTop (𝓝 (Real.exp (-(M.T * (M.toSamplerData.proposalDensity 0 / M.p x) * a * u)))) :=
  submesh_first_entry M hx hδ hr ha hu

-- The rank and the corrected evidence use the same stopped Gaussian row.
include hx hδ hr in
example :
    TendstoInDistribution (fun n ω =>
      (population n * occupancyScale n (δ n) *
        currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)),
        Real.sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence)))
      atTop id (runLaw M.toSamplerData)
      ((fineExponential (fineRate_pos M x) : Measure ℝ).prod
        (gaussianReal 0 (lateVariance M).toNNReal)) :=
  submesh_cutoff_joint M hx hδ hr

include hx hδ hr in
example (hp : 0 < p) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |fineMaximum M δ n ω ^ p - fineMomentAtHit M δ p n ω|}) atTop (𝓝 0) :=
  submesh_rank_collapse M hx hδ hr hp ε he

include hx hδ hr in
example {ε η : ℝ} (he : 0 < ε) (hη : 0 < η) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      let k := stopIndex M.toSamplerData n ω (δ n)
      η ≤ strictCount M (currentMass M n ω k -
        ε / (population n * occupancyScale n (δ n))) n ω k / population n}) atTop (𝓝 0) :=
  submesh_live_concentration M hx hδ hr he hη

-- This law uses the exact crossing. The first coordinate is the peak
-- coefficient times a power of the exponential. The second is Gaussian.
include hx hδ hr ht in
example (hj : Tendsto (occupancyTimeRatio M δ) atTop (𝓝 j)) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (t n - firstHitTime M (δ n) n ω))
      atTop (fun z => j*z.1 + z.2 / M.evidence) (runLaw M.toSamplerData)
        ((finePowerLaw (fineRate_pos M x) (meshPeakCoefficient M x) (peakExponent M)).prod
          (gaussianReal 0 (lateVariance M).toNNReal)) :=
  submesh_time_law M hx hδ hr ht hj

-- The fitted statistic retains a model-dependent shift for positive j.
include hx hδ hr ht in
example (hj : Tendsto (occupancyTimeRatio M δ) atTop (𝓝 j)) :
    TendstoInDistribution (fun n ω => stoppedTotal M (hδ n) n ω *
      (t n - firstHitTime M (δ n) n ω) /
      g3EvidenceSE M n (stopIndex M.toSamplerData n ω (δ n)) ω)
      atTop (fun z => (M.evidence*j*z.1 + z.2) / Real.sqrt (lateVariance M))
      (runLaw M.toSamplerData) (fineJointLaw M x (meshPeakCoefficient M x) (peakExponent M)) :=
  submesh_time_pivot_law M hx hδ hr ht hj

include hx hδ hr ht in
example (hj : Tendsto (occupancyTimeRatio M δ) atTop atTop) :
    TendstoInDistribution (fun n ω => (population n * occupancyScale n (δ n))^peakExponent M *
      (t n - firstHitTime M (δ n) n ω)) atTop id (runLaw M.toSamplerData)
      (finePowerLaw (fineRate_pos M x) (meshPeakCoefficient M x) (peakExponent M)) :=
  submesh_time_peak_law M hx hδ hr ht hj

-- A finite positive ratio and a crossing supplied by the theory.
include hx in
example (hdim : 4*M.b < (d:ℝ)) (hB : 0 < B) :
    ∃ s : ℕ → ℝ,
      (∀ n, 0 < s n ∧ remainderCentre M (s n) = fineTolerance M B n * deadCentre M (s n)) ∧
      TendstoInDistribution (fun n ω => Real.sqrt (population n) *
        (s n - firstHitTime M (fineTolerance M B n) n ω))
        atTop (fun z => (B^peakExponent M)⁻¹ * z.1 + z.2 / M.evidence)
        (runLaw M.toSamplerData) (fineJointLaw M x (meshPeakCoefficient M x) (peakExponent M)) := by
  obtain ⟨s,hs,hh,_⟩ := submesh_endpoint M hx (fineTolerance_pos M B)
    (fineTolerance_submesh M hdim hB) (fineTolerance_ratio M hdim hB)
  exact ⟨s,hs,hh⟩

end BelowMesh

section MovingSubsets
open ParticleReview.Shrinking
open scoped Topology NNReal
variable {δ t : ℕ → ℝ} {D : ℕ → Set (Point d)} {U ρ : ℝ}

-- The fresh order is included in the sigma algebra. The bound retains
-- the probability of the prefix event even when that event is rare.
example (M : Model d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n j k : ℕ} {a m L : ℝ} {E : Set (Noise M.toSamplerData n)},
      j ≤ k → 2 ≤ m → MeasurableSet[deletionSigma M.toSamplerData n j] E →
      (∀ ω ∈ E, m ≤ strictCount M a n ω j) →
      (runLaw M.toSamplerData n).real {ω | ω ∈ E ∧ a ≤ currentMass M n ω k ∧
        (∑ i ∈ Finset.Ico j k, currentMass M n ω i / population n) ≤ L} ≤
      (runLaw M.toSamplerData n).real E * (population n / (m-1)) *
        Real.exp (-((k:ℝ)-j) / population n + C*L) :=
  gaussian_reciprocal_bound M

example (M : Model d) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hU : ∀ᶠ n in atTop, population n * δ n ≤ U) {η : ℝ} (hη : 0 < η) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | population n * occupancyScale n (δ n) *
        currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) ∉ Ico a b} ≤ η :=
  gaussian_occupancy_cutoff M hδ hd U hU hη

-- No limit of Nδ or of the rescaled volumes is required.
example (M : Model d) (hD : ∀ n, MeasurableSet (D n)) (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0)) (hU : ∀ᶠ n in atTop, population n * δ n ≤ U) :
    ModePresent M δ D ↔ ∀ a : ℝ, 0 < a → Tendsto (fun n =>
      population n * occupancyScale n (δ n) * M.prior.real (occupancyOutside M δ D a n) *
        Real.exp (-(population n * M.prior.real (occupancyInside M δ D a n) *
          Real.log (1 / δ n)))) atTop (𝓝 0) :=
  gaussian_occupancy_iff M hD hδ hd U hU

example (M : Model d) (hD : ∀ n, MeasurableSet (D n)) (hδ : ∀ n, 0 < δ n)
    (hρ : 0 < ρ) (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) :
    ModePresent M δ D ↔ ∀ a : ℝ, 0 < a →
      ModeLarge M δ (fun n => D n ∩ {x | M.mass x < a / population n}) :=
  mesh_occupancy_iff M hD hδ hρ hr

example (M : Model d) (hD : ∀ n, MeasurableSet (D n)) (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0)) (hU : ∀ᶠ n in atTop, population n * δ n ≤ U)
    {B : ℝ} (hB : ∀ᶠ n in atTop, Real.log (1 / δ n) / occupancyScale n (δ n) ≤ B) :
    ModePresent M δ D ↔ ∀ a : ℝ, 0 < a → Tendsto (fun n =>
      population n * occupancyScale n (δ n) * M.prior.real (occupancyOutside M δ D a n))
      atTop (𝓝 0) :=
  (gaussian_occupancy_iff M hD hδ hd U hU).trans (occupancy_condition_full M hD hδ hd hB)

-- Below the mesh the same condition governs the raw law and the fitted pivot.
example (M : Model d) (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    (∃ v : ℝ≥0, TendstoInDistribution
      (fun n ω => Real.sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 v)) ↔
    TendstoInDistribution (fun n ω => stoppedTotal M (hδ n) n ω *
      (t n - firstHitTime M (δ n) n ω) /
      g3EvidenceSE M n (stopIndex M.toSamplerData n ω (δ n)) ω)
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) :=
  (submesh_time_iff M hδ hr ht).trans (submesh_time_pivot_iff M hδ hr ht).symm

example (M : Model d) (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hdim : (d:ℝ) = 4 * M.b) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (t n - firstHitTime M (δ n) n ω)) atTop id (runLaw M.toSamplerData)
        (gaussianReal 0 (lateVariance M / M.evidence ^ 2).toNNReal) :=
  (submesh_time_clt M hδ hr ht hdim.le).1

example (M : Model d) (hD : ∀ n, MeasurableSet (D n)) {α : ℝ} (hα : 1 < α) :
    ModePresent M (fun n => 1 / population n ^ α) D ↔ ∀ a : ℝ, 0 < a →
      Tendsto (fun n => population n * (1 + (α - 1) * Real.log (population n)) *
        M.prior.real (occupancyOutside M (fun n => 1 / population n ^ α) D a n))
        atTop (𝓝 0) :=
  gaussian_occupancy_power M hD hα

-- The same rank interval is visited with high probability and empty at the hit
-- with high probability.
example (M : Model d) (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0)) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ∀ l ≤ stopIndex M.toSamplerData n ω (δ n), ∀ i,
        live M.toSamplerData n ω l i ∉ occupancyAnnulus M n}) atTop (𝓝 0) ∧
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ∃ i, live M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n)) i ∈
        occupancyAnnulus M n}) atTop (𝓝 0) :=
  submesh_annulus M hδ hr

example (M : Model d) (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    (∀ B : ℝ, Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      Real.sqrt (population n) * (t n - firstHitTime M (δ n) n ω) ≤ B}) atTop (𝓝 0)) ↔
      Tendsto (occupancyTimeRatio M δ) atTop atTop :=
  submesh_time_escape_iff M hδ hr ht

end MovingSubsets

section PopulationMesh
open ParticleReview.Shrinking
open scoped Topology
variable {δ t : ℕ → ℝ} {x : Point d} {ρ p a : ℝ}

-- At a tie the strict fraction excludes every label at the boundary.
example (M : Model d) (a : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    liveMean M.toSamplerData n ω k (rankMark M (a / population n)) =
      min 1 (meshTotal M a n ω k / (population n * remainingWeight n k)) :=
  (meshTotal_bridge M a n ω k).2

example (hx : M.V x = 0) (ha : 0 ≤ a) (hab : a ≤ b) (J : ℕ) :
    Tendsto (fun n => ∑ k ∈ Finset.range (completed n J), ∫ ω,
      |meshCellPrediction M a b n ω k - meshCellRate M x a b n ω k|
        ∂runLaw M.toSamplerData n) atTop (𝓝 0) :=
  mesh_cell_birth_error hx ha hab J

example (M : Model d) (ha : 0 ≤ a) {ε η : ℝ} (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      ∃ k ≥ completed n J, ε ≤ |meshTotal M a n ω k -
        meshTotal M a n ω (completed n J)|} ≤ η :=
  meshTotal_tail M ha he hη

-- The actual stopped rank moment and evidence have independent limits.
example (M : Model d) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) (hp : 0 < p) :
    TendstoInDistribution (fun n ω =>
      (meshMoment M p n ω (stopIndex M.toSamplerData n ω (δ n)),
        Real.sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence))) atTop id
      (runLaw M.toSamplerData)
      ((meshRankLaw M (meshMass_pos M hr) hp : Measure ℝ).prod
        (gaussianReal 0 (lateVariance M).toNNReal)) :=
  mesh_hit_joint M hδ hr hρ hp

-- The model supplies a peak and the theorem supplies the exact fluid crossing.
example (M : Model d) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) (hdim : 4*M.b ≤ (d:ℝ)) :
    ∃ (x : Point d) (t : ℕ → ℝ), M.V x = 0 ∧
      (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) ∧
      TendstoInDistribution (fun n ω => (population n)^(peakExponent M) *
        (t n - firstHitTime M (δ n) n ω)) atTop id (runLaw M.toSamplerData)
          (meshEndpointLaw M x hr : Measure ℝ) := by
  obtain ⟨x,hx⟩ := M.minimum_zero
  obtain ⟨t,ht,h⟩ := mesh_endpoint M hx hδ hr hρ hdim
  exact ⟨x,t,hx,ht,h⟩

example (M : Model d) (hx : M.V x = 0) (hr : 0 < ρ)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = ρ / population n * deadCentre M (t n))
    (hdim : 4*M.b ≤ (d:ℝ)) :
    TendstoInDistribution (fun n ω => (population n)^(peakExponent M) *
      (t n - firstHitTime M (ρ / population n) n ω)) atTop id (runLaw M.toSamplerData)
        (meshEndpointLaw M x hr : Measure ℝ) :=
  mesh_time_exact M hx hr ht hdim

example (M : Model d) (hx : M.V x = 0) (hp : 0 < p) {u : ℝ} (hu : 0 < u)
    {ν : ∀ j : ℕ, ProbabilityMeasure (Fin (meshSize j) → Set.Icc (0:ℝ) 1)}
    (hν : ∀ j, MeshGridMoments M x p (meshWidth j) (ν j)) (r : ℝ) :
    Tendsto (fun j => ∫ y, meshPhase r (meshCubeGrid p (meshWidth j) (meshSize j) u y)
      ∂(ν j : Measure _)) atTop (𝓝 (charFun (meshRankLaw M hu hp : Measure ℝ) r)) :=
  meshRankLaw_charFun M hx hu hp hν r

-- A single limit works for all continuous tests of the strict fractions.
example (M : Model d) {A : ℕ → ℝ} (hx : M.V x = 0) (m : ℕ) (hz : A 0 = 0) (hm : Monotone A)
    (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) :
    ∃ ν : ProbabilityMeasure (Fin m → Set.Icc (0:ℝ) 1),
      (∀ k : Fin m → ℕ,
        (∫ y : Fin m → Set.Icc (0:ℝ) 1, ∏ i, (((y i).val : ℂ)^k i) ∂(ν : Measure _)) =
          ∏ i : Fin m, (Real.exp (-(A (i.val+1)-A i.val)*meshExponent M x (k i)) : ℂ)) ∧
      ∀ f : (Fin m → Set.Icc (0:ℝ) 1) → ℂ, Continuous f → ∀ s : ℝ,
        Tendsto (fun n => ∫ ω, f (meshFractions M (fun i => A (i.val+1)) δ n ω) *
          meshEvidencePhase M δ s n ω ∂runLaw M.toSamplerData n) atTop
          (𝓝 ((∫ y, f (meshCDF (ρ*M.evidence) (meshMass_pos M hr) y) ∂(ν : Measure _)) *
            (Real.exp (-(s^2/2)*lateVariance M) : ℂ))) :=
  mesh_fractions_joint M hx m hz hm hδ hr hρ

end PopulationMesh

section ModerateBounds
open ParticleReview.Moderate
open scoped Topology
variable {h : ℕ → ℝ}

-- The strict count is taken on the original row, including possible initial clearance.
example (M : Model d) (hb : 0 < b) (hh : Scale h) :
    MDP (runLaw M.toSamplerData) h
      (fun n ω => ((firstStrictCount M b n ω : ℝ) - population n * b) / Real.sqrt (population n))
      (xiCov M b (cutTest M (r b) (fun _ => 1)) b (cutTest M (r b) (fun _ => 1))) :=
  firstStrictCount_mdp M hh hb

example (M : Model d) (hb : 0 < b) (hh : Scale h) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => Real.log ((runLaw M.toSamplerData n).real {ω |
      x*h n ≤ ((firstStrictCount M b n ω : ℝ) - population n * b) /
        Real.sqrt (population n)}) / h n^2) atTop
      (𝓝 (-(x^2/(2*clearanceVariance M b)))) :=
  ((firstStrictCount_mdp M hh hb).log_tail_ge hh hx).2

example (M : Model d) (hb : 0 < b) (hH : b < H) {a : ℝ} (ha : 0 < a) (hu : a < 1/2)
    {x : ℝ} (hx : 0 < x) :
    let h := fun n => population n ^ a
    Tendsto (fun n => Real.log ((runLaw M.toSamplerData n).real {ω |
      ((hit (.gaussian M) H b n ω : ℝ) - population n * b) /
        Real.sqrt (population n) ≤ -x*h n}) / h n^2) atTop
      (𝓝 (-(x^2/(2*clearanceVariance M b)))) :=
  ((cappedCount_mdp M (Scale.power ha hu) hb hH).log_tail_le (Scale.power ha hu) hx).2

example (M : Model d) (hb : 0 < b) (hh : Scale h) (E : Set ℝ) (x : ℝ)
    (hx : x ∈ interior E) (s : ℝ) (hs : x^2/(2*clearanceVariance M b) < s) :
    ∀ᶠ n in atTop, Real.exp (-s*h n^2) ≤ (runLaw M.toSamplerData n).real {ω |
      ((firstStrictCount M b n ω : ℝ) - population n * b) /
        (Real.sqrt (population n)*h n) ∈ E} := by
  simpa only [div_div] using (firstStrictCount_mdp M hh hb).lower_set hh E x hx s hs

example (M : Model d) (hb : 0 ≤ b) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∃ j, currentMass M n ω j < r b :=
  gaussian_clearance_ae M hb n

example (M : Model d) (ht : 0 ≤ b) (hh : Scale h) {f : Point d → ℝ}
    (hf : EvidenceBounds.BB f) :
    Moderate.Small (runLaw M.toSamplerData) h (fun n ω => centeredRecord M n ω b f) ↔
      xiCov M b f b f = 0 :=
  record_small_iff M hh ht f hf.meas hf.bound

end ModerateBounds

section LateBounds
open ParticleReview.Shrinking
open scoped Topology BoundedContinuousFunction
variable {δ t : ℕ → ℝ} {p : ℕ}

example (M : Model d) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      B ≤ (population n)^(min (1/2) (peakExponent M)) *
        |t n - firstHitTime M (δ n) n ω|} ≤ η :=
  shrinking_time_endpoint_all M hδ hd ht hη

example (M : Model d) {A : ℕ → Set (Point d)} (hA : ∀ n, MeasurableSet (A n))
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop) {c : ℝ} (hc : c < M.evidence)
    (hs : ∀ᶠ n in atTop, ∀ x ∈ A n, M.mass x < c*δ n) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ∀ i, live M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n)) i ∉ A n})
      atTop (𝓝 0) ↔
    Tendsto (fun n => population n * M.prior.real (A n) * Real.log (1 / δ n)) atTop atTop :=
  gaussian_mode_iff M hA hδ hd hbig hc hs

-- This bound applies on every sufficiently large row satisfying the inequality.
example (M : Model d) {A : ℕ → Set (Point d)} (hA : ∀ n, MeasurableSet (A n))
    (hs : ∀ᶠ n in atTop, ∀ x ∈ A n, M.mass x < r 1)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop,
      population n * M.prior.real (A n) * Real.log (1 / δ n) ≤ B →
      ε ≤ (runLaw M.toSamplerData n).real {ω |
        ∀ l ≤ stopIndex M.toSamplerData n ω (δ n), ∀ i, live M.toSamplerData n ω l i ∉ A n} :=
  gaussian_mode_miss_lower M hA hs hδ hd B

example (M : Model d) {f g : Point d → ℝ} (hf : EvidenceBounds.BB f) (hg : EvidenceBounds.BB g)
    {J K : EventRule M} (hj : ∀ n, Measurable (J n)) (hk : ∀ n, Measurable (K n))
    (hJ : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ J n ω)
    (hK : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ K n ω) (hp : 0 < p) :
    let Q := lateMarkVariance (.gaussian M)
    FitLp M (fun n ω => lateCov (.gaussian M) f g n ω (J n ω) (K n ω))
      ((Q (fun x => f x + g x) - Q f - Q g) / 2) p :=
  gaussian_late_cov_pair_lp M hf hg hj hk hJ hK hp

example (M : Model d) {f : Point d → ℝ} (hf : EvidenceBounds.BB f)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) (hp : 0 < p)
    (hi : Integrable (fun x => (M.likelihood x)⁻¹^(2*p+1)) M.prior) :
    FitLp M (fun n ω => gridPosteriorVariance M f n ω (stopIndex M.toSamplerData n ω (δ n)))
      (lateMarkVariance (.gaussian M) (posteriorInfluence M f)) p :=
  gridPosteriorVariance_shrinking_lp M hp hi hf.meas hf.bound.choose_spec hδ hd

-- Only the fit is capped. No inverse likelihood assumption is needed.
example {m : ℕ} {F : Fin m → Point d →ᵇ ℝ} {c : Fin m → ℝ} {k : EventRule M}
    {V : ℝ} (h : G3PosteriorInference M F c k V) (hp : 0 < p) :
    FitLp M (fun n ω => min (posteriorContrastVariance c (g3PosteriorCov M F n ω (k n ω)))
      (population n^6)) V p :=
  h.fit_capped_lp hp

end LateBounds

section PhysicalStop
open ParticleReview.Shrinking
open scoped Topology BoundedContinuousFunction NNReal

-- The exact centre solves the fluid crossing equation on each row.
example (M : Model d) {δ t : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n) * M.evidence *
      (t n - firstHitTime M (δ n) n ω +
        Real.log (stopMean M δ n ω / fluidLiveMean M (t n) M.likelihood)))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 (lateVariance M).toNNReal) :=
  (shrinking_time_corrected_all M hδ hd ht).1

-- The uncorrected law has a sharp dimension restriction.
example (M : Model d) (hdim : (d:ℝ) < 4*M.b) {δ t : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (t n - firstHitTime M (δ n) n ω)) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 (lateVariance M / M.evidence ^ 2).toNNReal) :=
  shrinking_time_raw M hdim hδ hd ht

example (M : Model d) (hdim : 4*M.b ≤ (d:ℝ)) :
    ∃ δ t : ℕ → ℝ, (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) ∧
      ∀ v : ℝ≥0, ¬ TendstoInDistribution
        (fun n ω => Real.sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
        atTop id (runLaw M.toSamplerData) (gaussianReal 0 v) := by
  obtain ⟨δ,t,hδ,hd,ht,h,_⟩ := shrinking_time_counterexample M hdim
  exact ⟨δ,t,hδ,hd,ht,h⟩

-- A bounded Borel posterior observable, with its actual stopped variance.
example (M : Model d) {f : Point d → ℝ} (hf : EvidenceBounds.BB f)
    (hn : ¬ ∃ a : ℝ, f =ᵐ[M.prior] fun _ => a)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    let J := fun n ω => stopIndex M.toSamplerData n ω (δ n)
    let V := lateMarkVariance (.gaussian M) (posteriorInfluence M f)
    0 < V ∧ Tendsto (fun n => population n * variance
      (fun ω => gridPosterior (.gaussian M) f n ω (J n ω)) (runLaw M.toSamplerData n))
      atTop (𝓝 V) := by
  obtain ⟨h,_,hv,_⟩ := gaussian_late_posterior_moments M hf.meas hf.bound.choose_spec
    (fun n => measurable_stopIndex ..) (gaussian_late_stop M hδ hd)
  exact ⟨(latePosteriorVariance_pos_iff M hf h.mark.limit).mpr hn,hv⟩

-- The original G3 contrast uses the observed mean and the same stopped run.
example (M : Model d) {p : ℕ} (F : Fin p → Point d →ᵇ ℝ) (c : Fin p → ℝ)
    (hn : ¬ ∃ a : ℝ, (fun x => ∑ i, c i * F i x) =ᵐ[M.prior] fun _ => a)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => g3PosteriorPivot M F c n ω
      (stopIndex M.toSamplerData n ω (δ n))) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 1) :=
  (g3Posterior_shrinking M F c hn hδ hd).pivot

-- Prior redraws satisfy the cutoff condition.
example (M : Model d) : ∃ C, ScheduleBound (.priorRedraw M) C :=
  ⟨_,priorRedraw_scheduleBound M⟩

-- Mean consistency of the marked G3 fit at the strict hit.
example (M : Model d) {f : Point d → ℝ} (hf : EvidenceBounds.BB f)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    let R := RefreshSchedule.priorRedraw M
    let J := fun n ω => R.stopIndex n ω (δ n)
    let V := lateMarkVariance R f
    G3MeanConsistency M (fun n ω => lateCov R f f n ω (J n ω) (J n ω)) V ∧
      (0 < V ↔ ¬ ∃ a : ℝ, f =ᵐ[M.prior] fun _ => a) :=
  ((priorRedraw_scheduleBound M).shrinking_mark hf hδ hd).2

-- This maximum includes each live population up to and including the hit.
example (M : Model d) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ∃ j ≤ stopIndex M.toSamplerData n ω (δ n), ∃ i,
        ε * population n ≤ familyLiveCount (.gaussian M) n j i ω}) atTop (𝓝 0)) ↔
      Tendsto (fun n => population n * δ n) atTop atTop := by
  simpa only [RefreshSchedule.gaussian_stopIndex] using gaussian_stopped_family_iff M hδ hd

-- The strict rank cut stays occupied after the first visit, on every stream.
example (a : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    (∀ i, a ≤ M.mass (S.live n ω k i)) ↔
      ∀ j ≤ k, ∀ i, a ≤ M.mass (S.live n ω j i) :=
  rank_absent_iff M S a n ω k

-- The probability of absence at the hit tends to zero exactly in this regime.
example (M : Model d) {a δ : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ∀ i, a n ≤ M.mass (live M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n)) i)})
        atTop (𝓝 0) ↔
      Tendsto (fun n => population n * a n * Real.log (1 / δ n)) atTop atTop :=
  gaussian_rare_present_iff M ha hδ hd

-- The physical log clock lags any horizon diverging above log N.
example (M : Model d) {u : ℕ → ℝ}
    (hu : Tendsto (fun n => u n - Real.log (population n)) atTop atTop) (A : ℝ) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      u n - physicalClock (.gaussian M) n ω (u n) ≤ A}) atTop (𝓝 0) :=
  gaussian_horizon_clock_lag M hu A

-- A super-exponential bound for the historical count of every founder.
example {u : ℕ → ℝ} (hu : Tendsto u atTop atTop)
    (hs : Tendsto (fun n => u n / Real.sqrt (population n)) atTop (𝓝 0))
    (hH : 0 ≤ H) {ε L : ℝ} (he : 0 < ε) (hL : 0 < L) :
    ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω | ∃ j ≤ completed n H, ∃ i,
      ε * Real.sqrt (population n) * u n ≤ familyRecordCount S n j i ω} ≤
        Real.exp (-L * u n ^ 2) :=
  family_moderate S hH he hu hs hL

end PhysicalStop

section LateTotals
open ParticleReview.Shrinking
open scoped Topology

-- Every deterministic horizon tending to infinity, including nonintegral ones.
example (M : Model d) {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    let Y := fun n ω => total M.toSamplerData n ω (completed n (u n))
    TendstoInDistribution (fun n ω => Real.sqrt (population n) * (Y n ω - M.evidence))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 (lateVariance M).toNNReal) ∧
    Tendsto (fun n => population n * variance (Y n) (runLaw M.toSamplerData n))
      atTop (𝓝 (lateVariance M)) :=
  ⟨(growingEvidence_all M hu).1.clt,(growingEvidence_all M hu).1.variance⟩

-- The first strict stop for any positive tolerance sequence tending to zero.
example (M : Model d) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    let Z := fun n => stoppedTotal M (hδ n) n
    let se := fun n ω => g3EvidenceSE M n (stopIndex M.toSamplerData n ω (δ n)) ω
    TendstoInDistribution (fun n ω => (Z n ω - M.evidence) / se n ω)
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) ∧
    TendstoInDistribution (fun n ω => Z n ω * (Real.log (Z n ω) - Real.log M.evidence) / se n ω)
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) :=
  (shrinking_studentization_all M hδ hd).2.2.2.2.2.2

-- In particular δ = 1/N. The infinite sum uses the same finite run for its fit.
example (M : Model d) :
    TendstoInDistribution (fun n ω => (infiniteTotal (.gaussian M) M.likelihood n ω - M.evidence) /
      g3EvidenceSE M n (stopIndex M.toSamplerData n ω (1 / population n)) ω)
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  have hn : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  exact (infinite_evidence_all M (δ := fun n => 1 / population n)
    (fun n => by unfold population; positivity) (tendsto_const_nhds.div_atTop hn)).2.2.2.2.1

-- Mix an infinite sum and a stopped signed quadrature on one physical row.
-- Estimate the contrast with the combined mark at the finite stop.
example (M : Model d) (F : Fin 2 → Point d → ℝ) (hf : ∀ i, EvidenceBounds.BB (F i))
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) (c : Fin 2 → ℝ) :
    let J := fun n ω => stopIndex M.toSamplerData n ω (δ n)
    let Y := fun n ω (i : Fin 2) => if i = 0 then infiniteTotal (.gaussian M) (F i) n ω
      else markedTotal M n ω (J n ω) (F i)
    let K := lateMatrix (.gaussian M) F
    ReportScale M Y (fun i => ∫ x, F i x ∂M.prior) K ∧
      LateMarkLimits (.gaussian M) (fun x => ∑ i, c i * F i x)
        (fun n ω => ∑ i, c i * Y n ω i) J (∑ i, ∑ j, c i * c j * K i j) := by
  intro J Y K
  have hm n : Measurable (J n) := measurable_stopIndex ..
  have hl := gaussian_late_stop M hδ hd
  have h := gaussian_late_joint M F hf Y (by
    intro i
    by_cases hi : i = 0
    · exact Or.inl fun n ω => ite_eq_left hi
    · exact Or.inr ⟨J,hm,hl,fun n ω => ite_eq_right hi⟩)
  exact ⟨h.2.1,h.2.2.2 c hm hl⟩

end LateTotals

section GrowingHorizons
open ParticleReview.Shrinking
open scoped Topology

-- One window covers all deterministic sequences, including nonintegral times.
example (M : Model d) :
    ∃ b : ℕ → ℕ, Monotone b ∧ Tendsto b atTop atTop ∧
      ∀ u : ℕ → ℝ, (∀ᶠ n in atTop, u n ∈ Icc 1 (b n : ℝ)) →
        EvidenceLimits M (fun n _ => completed n (u n)) u := by
  obtain ⟨b,hb,ht,h⟩ := growingEvidence M
  exact ⟨b,hb,ht,fun u hu => (h u hu).1⟩

-- Evaluate the G3 fit on the same stream and at the same uncapped stop.
example (M : Model d) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ Antitone a ∧ Tendsto a atTop (𝓝 0) ∧
      ∀ (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n), Tendsto δ atTop (𝓝 0) →
        (∀ᶠ n in atTop, a n ≤ δ n) →
        TendstoInDistribution (fun n ω => (stoppedTotal M (hδ n) n ω - M.evidence) /
          g3EvidenceSE M n (stopIndex M.toSamplerData n ω (δ n)) ω)
          atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  obtain ⟨a,ha,hm,ht,h⟩ := shrinking_studentization M
  exact ⟨a,ha,hm,ht,fun δ hδ hd hf => (h δ hδ hd hf).2.2.2.1⟩

-- A fixed strict indicator allows arbitrary shrinking rates.
example (M : Model d) (hb : 0 < b) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    let g := cutTest M (r b) (fun _ => 1)
    TendstoInDistribution (fun n ω =>
      (markedTotal M n ω (stopIndex M.toSamplerData n ω (δ n)) g - r b) /
        (Real.sqrt (g3StoppedCov M (δ n) g g n ω) / Real.sqrt (population n)))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) :=
  gaussian_stopped_cut_standardNormal M hb hδ hd

example (hrev : S.Reversible) :
    ∃ b : ℕ → ℕ, Monotone b ∧ Tendsto b atTop atTop ∧
      ∀ u : ℕ → ℝ, (∀ᶠ n in atTop, u n ∈ Icc 1 (b n : ℝ)) → ClockLimits S u :=
  growing_clock S hrev

-- Allow one extra time unit for capped threshold reports.
example (hrev : S.Reversible) {a : ℕ} (F : Fin a → PathTest d) :
    ∃ (Q : ∀ j : ℕ, ProbabilityMeasure (LimitPaths (j:ℝ) (Fin a))) (b : ℕ → ℕ),
      Monotone b ∧ Tendsto b atTop atTop ∧
      ∀ J : ℕ → ℕ, (∀ᶠ n in atTop, J n ≤ b n) →
        Tendsto (fun n => polygonDistance M (J n) (jointPathValue S F (J n + 1))
          (Q (J n)) n) atTop (𝓝 0) := by
  obtain ⟨Q,b,_,hb,ht,h⟩ := growingPath_distance S F hrev
    (H := fun j => j + 1) (fun _ => lt_add_one _)
  exact ⟨Q,b,hb,ht,fun J hJ => (h J hJ).1⟩

-- The same allowance works on every real prefix, even the singleton at zero.
example (hrev : S.Reversible) {a : ℕ} (F : Fin a → PathTest d) :
    ∃ (Q : ∀ B : ℝ, 0 ≤ B → ProbabilityMeasure (LimitPaths B (Fin a))) (b : ℕ → ℕ),
      (∀ B hb, ScheduledPathCLT M B (jointPathValue S F (B+1)) (jointPathCov S F) (Q B hb)) ∧
      (∀ B D hb (h : B ≤ D), (Q D (hb.trans h)).map (prefixPath h) = Q B hb) ∧
      Monotone b ∧ Tendsto b atTop atTop ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (B : ℝ) (hb : 0 ≤ B), B ≤ b n →
        RawComparison (runLaw M.toSamplerData n)
          (fun ω t => jointPathValue S F (b n + 1) n ω t) (Q B hb) ε := by
  obtain ⟨Q,b,hQ,hr,hb,ht,h⟩ := growingRawCLT S F hrev
    (H := fun j => j + 1) (fun _ => lt_add_one _)
  exact ⟨Q,b,hQ,hr,hb,ht,h b (Eventually.of_forall fun _ => le_rfl)⟩

-- For consistency the logarithmic range is explicit.
example (hrev : S.Reversible) {f : ℕ → Point d → ℝ} (hf : ∀ n, Measurable (f n))
    {B : ℝ} (bf : ∀ n x, |f n x| ≤ B) {c : ℝ} (hc : 0 ≤ c) (hs : c < totalExponent M) :
    Tendsto (fun n => lpNorm (supError (c * Real.log (population n)) (fun ω t =>
      S.recordAt n ω t (f n) - fluidRecordMean M t (f n))) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
  simpa using (record_log_lp S hrev hf bf 2 (by decide) hc hs).2

example (hrev : S.Reversible) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ B) →
      MemLp (allTotalError S f n) 2 (runLaw M.toSamplerData n) ∧
      lpNorm (allTotalError S f n) 2 (runLaw M.toSamplerData n) ≤
        C * population n ^ (-totalExponent M) := by
  simpa using allTotal_rate S hrev 2 (by decide) B

end GrowingHorizons

section GeneralTargets
open ParticleReview.Conull
open scoped Topology

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
  (μ : Measure E) [IsProbabilityMeasure μ] {L : E → ℝ} (hL : Measurable L)
  {t : ℕ} (ht : 0 < t) (K : Fin t → Kernel E E)
  (hK : ∀ i, IsMarkovKernel (K i)) (hr : ∀ i, (K i).IsReversible μ)

example (c : ℝ) (p : E × ℝ) : RandomRank.rank μ (fun _ => c) p = p.2 := by
  simp [RandomRank.rank, RandomRank.above, RandomRank.atom]

include hL in
example : (μ.prod unitDraw).map (RandomRank.rank μ L) = unitDraw :=
  RandomRank.map_rank μ hL

include hL in
example {x y : E × ℝ} (hx : x ∈ RandomRank.good μ L) (hy : y ∈ RandomRank.good μ L) :
    RandomRank.rank μ L y < RandomRank.rank μ L x ↔ RandomRank.scoreOrder μ L x y :=
  RandomRank.rank_lt_iff μ hL hy hx

section
include hL hK hr

example [NullSingletonClass (μ.map L)] :
    ∃ (R : RefreshSchedule (Plateau.witness t ht)) (P : Presentation R E),
      P.Realizes μ (RandomRank.scoreRank μ L) K ∧ R.Reversible ∧ P.Laws K :=
  RandomRank.atomlessCLT μ hL ht K hK hr

-- Evidence is centred at the original prior integral, even when L has atoms or zeros.
example (hH : 0 ≤ H) (hb : ∃ C : ℝ, ∀ x, |L x| ≤ C) :
    ∃ (R : RefreshSchedule (Plateau.witness t ht)) (P : Presentation R (E × ℝ)),
      P.Realizes (μ.prod unitDraw) (RandomRank.rank μ L) (fun i => RandomRank.augment (K i)) ∧
      JointLimit P.targetLaw (fun _ : Fin 1 => P.targetTotalAt H (L ∘ Prod.fst))
        (fun _ => ∫ x, L x ∂μ) (fun _ _ => P.targetTotalCov (fun i => RandomRank.augment (K i))
          H (L ∘ Prod.fst) H (L ∘ Prod.fst)) := by
  obtain ⟨R,P,h,_,hh⟩ := RandomRank.evidenceCLT μ hL ht K hK hr
  exact ⟨R,P,h,hh hH (fun _ : Fin 1 => ⟨H,hH,le_rfl⟩)
    (fun _ => L) (fun _ => hL) (fun _ => hb)⟩

example {a : ℕ} (F : Fin a → TargetPathTest (E × ℝ)) (hb : 0 ≤ b) (hH : b < H) :
    ∃ (R : RefreshSchedule (Plateau.witness t ht)) (P : Presentation R (E × ℝ)),
      P.Realizes (μ.prod unitDraw) (RandomRank.rank μ L) (fun i => RandomRank.augment (K i)) ∧
      ∃ Q : ProbabilityMeasure (LimitPaths b (Fin a)),
        PathLimit P.targetLaw b (P.targetPathValue F H)
          (P.nativePathCov F (fun i => RandomRank.augment (K i))) Q := by
  obtain ⟨R,P,h,hR,_⟩ := RandomRank.scoreCLT μ hL ht K hK hr
  exact ⟨R,P,h,P.nativeJointPathCLT F hR h hb hH⟩

example (hp : ∀ x, 0 < L x) (hb : ∃ C : ℝ, ∀ x, |L x| ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R : RefreshSchedule (Plateau.witness t ht)) (P : Presentation R (E × ℝ)),
      P.Realizes (μ.prod unitDraw) (RandomRank.rank μ L) (fun i => RandomRank.augment (K i)) ∧
      let g := RandomRank.scorePayoff P hL hp hb
      ∃ s : ℝ, 0 < s ∧ g.gapCentre δ s = 0 ∧
        Tendsto (fun n => Real.sqrt (population n) *
          ((∫ ζ, g.observed δ (L ∘ Prod.fst) n ζ ∂P.targetLaw n) - ∫ x, L x ∂μ)) atTop (𝓝 0) := by
  obtain ⟨R,P,h,_,hh⟩ := RandomRank.stoppedScoreCLT μ hL hp hb ht K hK hr
  obtain ⟨s,hs,he,_,_,_,_,_,hmean,_⟩ := hh hδ
  exact ⟨R,P,h,s,hs,he,hmean⟩

-- A single outer probability controls every sufficiently small tolerance.
example (hp : ∀ x, 0 < L x) (hb : ∀ x, L x ≤ 1)
    (hpeak : ∀ ε : ℝ, 0 < ε → 0 < μ.real {x | 1-ε < L x}) :
    ∃ (R : RefreshSchedule (Plateau.witness t ht)) (P : Presentation R (E × ℝ)),
      P.Realizes (μ.prod unitDraw) (RandomRank.rank μ L) (fun i => RandomRank.augment (K i)) ∧
      let g := RandomRank.scorePayoff P hL hp (RandomRank.unitBound hp hb)
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
        (P.targetLaw n).real {ζ | ∃ δ : ℝ, 0 < δ ∧ δ < η ∧
          ε ≤ |remainingWeight n (g.index δ n ζ) / δ - ∫ x, L x ∂μ|} ≤
          C / Real.sqrt (population n)^4 := by
  obtain ⟨R,P,h,_,_,hh⟩ := RandomRank.shrinkingScore μ hL hp hb hpeak ht K hK hr
  refine ⟨R,P,h,?_⟩
  intro g ε he
  obtain ⟨η,hη,he'⟩ := hh ε he
  obtain ⟨C,hC,hn⟩ := he' 4 (by decide)
  refine ⟨η,hη,C,hC,hn.mono fun _ hm => le_trans (measureReal_mono ?_) hm⟩
  rintro ζ ⟨δ,hδ,hs,hx⟩
  exact ⟨δ,hδ,hs,Or.inl hx⟩

end

-- Here the victim and every acceptance decision use the score comparator.
include hL in
example {a : ℕ} (P : Presentation S (E × ℝ)) (hrev : S.Reversible)
    (R : Fin M.T → Kernel E E) (hm : ∀ i, IsMarkovKernel (R i))
    (hr : ∀ i, (R i).IsReversible μ)
    (h : P.Realizes (μ.prod unitDraw) (RandomRank.rank μ L) (fun i => RandomRank.augment (R i)))
    (hH : 0 ≤ H) (Q : Fin a → Conull.Stopped P H) :
    JointLimit P.targetLaw
      (fun i n ζ => (Q i).traceObserved n
        (RandomRank.orderedSequence M P.draw (RandomRank.scoreOrder μ L) n ζ))
      (fun i => P.targetCentre (Q i).comparison)
      (P.targetReportCov (fun i => RandomRank.augment (R i)) (fun i => (Q i).comparison)) :=
  RandomRank.scoreOrderStopped P hL hrev h hm hr P.measurable_draw
    (fun i => ae_of_all _ (h.2.2 i)) hH Q

end GeneralTargets

section ShrinkingTolerances
open ParticleReview.Shrinking
open scoped Topology

example (hrev : S.Reversible) {f : Point d → ℝ} {B ε : ℝ} (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ B) (he : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ∃ k, ε ≤
      |gridTotal S f n ω k - ∫ x, f x ∂M.prior|}) atTop (𝓝 0) :=
  gridTotal_uniform_lln S hrev hf bf he

example (hrev : S.Reversible) {f : Point d → ℝ} {B ε : ℝ} (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ B) (he : 0 < ε) {δ : ∀ n, Noise M.toSamplerData n → ℝ}
    (hδ : ∀ n ω, 0 < δ n ω) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ε ≤
      |Shrinking.stoppedPosterior S f hδ n ω - Shrinking.posteriorMean M f|}) atTop (𝓝 0) :=
  stoppedPosterior_lln S hrev hf bf hδ he

example {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto (fun n => Real.sqrt (population n) * δ n) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ ω,
      |Real.sqrt (population n) *
        (infiniteTotal S M.likelihood n ω - S.stoppedTotal (hδ n) n ω)| < ε :=
  infiniteTotal_evidence_root S hδ hd

example (M : Model d) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    ∃ t : ℕ → ℝ,
      (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) ∧
      Tendsto (fun n => t n + Real.log (δ n)) atTop (𝓝 (-Real.log M.evidence)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
        (runLaw M.toSamplerData n).real {ω |
          ε ≤ |(stopIndex M.toSamplerData n ω (δ n) : ℝ) / population n - t n|} ≤
          C / Real.sqrt (population n)^4 := by
  obtain ⟨t,ht,hl,_,hh⟩ := gaussian_stopping M hδ hd
  refine ⟨t,ht,hl,fun ε he => ?_⟩
  obtain ⟨C,hC,h⟩ := hh ε he 4 (by decide)
  exact ⟨C,hC,h.mono fun _ hn => (measureReal_mono fun _ ha => Or.inl ha).trans hn⟩

-- One founder's live descendants include children that accepted a proposal.
example (n k : ℕ) {q : ℕ} (hq : 0 < q) :
    (runLaw M.toSamplerData n).real {ω | ∃ j ≤ k, ∃ a,
      2 * q * Real.exp ((k:ℝ) / (n+1:ℝ)) ≤ familyLiveCount S n j a ω} ≤
      population n / 2^q := by
  refine le_trans (measureReal_mono ?_) (family_exponential_bound S n k hq)
  rintro ω ⟨j,hj,a,h⟩
  exact ⟨j,hj,a,h.trans (familyLiveCount_le_record S n j a ω)⟩

example (hrev : S.Reversible) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0))
    (hl : Tendsto (fun n => Real.log (population n) / (δ n * population n)) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | ∃ a, ε * population n ≤
        familyLiveCount S n (S.stopIndex n ω (δ n)) a ω} ≤ C / Real.sqrt (population n)^6 := by
  obtain ⟨C,hC,h⟩ := stopped_family_sublinear S hrev hδ hd hl he 6 (by decide)
  refine ⟨C,hC,h.mono fun _ hn => le_trans (measureReal_mono ?_) hn⟩
  exact fun _ ha => ⟨_,le_rfl,ha⟩

end ShrinkingTolerances

section Plateaus
open ParticleReview.Plateau
open scoped Topology

variable {m : ℕ} (w : Weights m) (P : RankPresentation S (Fin m × U))
  (T : Fin M.T → w.Transition)

example (x : Fin m × U) : w.decode (w.rank x) = x := w.decode_rank x

example (K : w.Transition) : K.kernel.IsReversible w.prior := K.reversible

example (i : Fin m) (u : U) :
    (Weights.Transition.identity w).sampleRow i u = (i,u) :=
  Weights.Transition.sampleRow_identity w i u

example (h : P.Realizes w.prior w.comparison (fun i => (T i).kernel))
    (z x : Fin m × U) (e : Fin M.T → Point d × ℝ)
    (hr : ∀ i, w.rank z ≤ w.rank (P.draw i x (e i))) :
    P.walk (P.likelihood z) x e = x :=
  w.walk_rejected P h.2.1 z x e hr

-- The top two states have equal scores. At their shared bin edge the
-- second state starts at zero. The last state has score zero.
example : Example.thirds.decode (1/3) = (1,Example.start) ∧
    Example.thirds.decode (2/3) = (2,Example.start) := Example.decode_edges

example (x : Fin 3 × U) : Example.score x.1 =
    if Example.thirds.rank x < 2/3 then 1 else 0 := Example.score_cut x

-- A score, a signed marked score and a repeated score use one run.
example {t : ℕ} (ht : 0 < t) (K : Fin t → w.Transition)
    (hH : 0 ≤ H) (g f : Fin m → ℝ) :
    let G : Fin 3 → Fin m → ℝ := ![g,fun j => g j * f j,g]
    ∃ (Y : RefreshSchedule (witness t ht)) (Q : RankPresentation Y (Fin m × U)),
      Q.draw = (fun i => (K i).draw) ∧ Q.mass = w.rank ∧
      w.EvidenceLaw Q H G (w.evidenceCov Q K hH G) := by
  intro G
  obtain ⟨Y,Q,_,hD,hm,hl⟩ := w.finiteStateCLT ht K
  exact ⟨Y,Q,hD,hm,hl hH G⟩

example (h : P.Realizes w.prior w.comparison (fun i => (T i).kernel)) :
    w.EvidenceLaw P 0 (fun i : Fin 0 => Fin.elim0 i)
      (w.evidenceCov P T le_rfl (fun i : Fin 0 => Fin.elim0 i)) :=
  w.simulatorCLT P T h le_rfl _

example (w : Weights (m+1)) (g : Fin (m+1) → ℝ) :
    ∑ i, w.p i * g i =
      g (Fin.last m) + ∑ j, Weights.jump g j * w.left j.succ :=
  w.payoff_centre g

example (h : P.Realizes w.prior w.comparison (fun i => (T i).kernel))
    (i : Fin m) (he : r H = w.left i) :
    Tendsto (fun n => (P.targetLaw n).real
      {ζ | ∀ j, (P.targetLive n ζ (completed n H) j).1 ≠ i}) atTop (𝓝 (1/2)) :=
  w.state_edge_limit P T h i he

-- An initially absent state may still arrive. After loss it cannot return.
example (hm : P.mass = w.rank) (i : Fin m) {n l k : ℕ}
    (ζ : RankPresentation.TargetNoise M (Fin m × U) n) (hlk : l ≤ k)
    (hl : ∃ j, (P.targetLive n ζ l j).1 = i) (hk : ∀ j, (P.targetLive n ζ k j).1 ≠ i) :
    ∀ s ≥ k, ∀ j, (P.targetLive n ζ s j).1 < i :=
  w.state_loss_permanent P i ζ hm hlk hl hk

example (h : P.Realizes w.prior w.comparison (fun i => (T i).kernel))
    (i : Fin m) (he : r H = w.left i) :
    Tendsto (fun n => (P.targetLaw n).real
      {ζ | ∃ s ≤ completed n H, ∀ j, (P.targetLive n ζ s j).1 ≠ i}) atTop (𝓝 (1/2)) :=
  w.state_edge_ever_limit P T h i he

example {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real
      {ω | ¬ ∃ j, (pureCopy M).currentMass n ω j < r (b n)}) atTop (𝓝 0) ↔
      Tendsto (fun n => population n * r (b n)) atTop atTop :=
  pureCopy_miss_vanish_iff M hb

-- After first reaching a small mass, observe the next N births.
example {b : ℕ → ℝ} (hb : Tendsto (fun n => population n * r (b n)) atTop (𝓝 0)) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real (Rare.reached M n (b n) ∩
      {ω | Rare.stoppedCount M n (Rare.first M n (b n)) (n+2) ω = 0}) /
      (runLaw M.toSamplerData n).real (Rare.reached M n (b n))) atTop (𝓝 1) :=
  Rare.linear_window_limit M (m := fun n => n+2) hb
    ⟨1, Eventually.of_forall fun n => by simp [population]⟩

end Plateaus

section GrowingBatches
open scoped Topology

-- The code k denotes K = k.val + 1 deaths on a row with N = n + 2 labels.
example {n : ℕ} (k : Growing.Width n) (ω : Growing.Noise M k) (j : ℕ) :
    Growing.recordMean S k ω j (fun _ => 1) = 1 + j * Growing.fraction k :=
  Growing.recordMean_one S k ω j

example {n : ℕ} (k : Growing.Width n) (ω : Growing.Noise M k) (j : ℕ) (a : ℝ) :
    1 - Growing.fraction k < Growing.recordMean S k ω j (cutTest M a (fun _ => 1)) ↔
      Growing.threshold S k ω j < a :=
  Growing.strict_rank S k ω j a

-- At width one the initial cloud, tie orders and attempt streams are preserved.
example (n : ℕ) : MeasurePreserving (Growing.singleNoise M n)
    (Growing.runLaw M (0 : Growing.Width n)) (NestedSampling.runLaw M.toSamplerData n) :=
  Growing.singleNoise_preserving M n

example (n : ℕ) (ω : Growing.Noise M (0 : Growing.Width n)) (j : ℕ) (f : Point d → ℝ) :
    Growing.recordMean S (0 : Growing.Width n) ω j f =
      S.recordMean n (Growing.singleNoise M n ω) j f :=
  Growing.recordMean_single S n ω j f

example (n : ℕ) (ω : Growing.Noise M (0 : Growing.Width n)) (t : ℝ) (f : Point d → ℝ) :
    Growing.recordAt S (0 : Growing.Width n) ω t f =
      S.recordAt n (Growing.singleNoise M n ω)
        (t / Growing.step (0 : Growing.Width n) / population n) f :=
  Growing.recordAt_single S n ω t f

-- The child law selects survivors from the same full pre-birth cloud for every slot.
example {n : ℕ} (k : Growing.Width n) (j : ℕ) :
    (fun ω => condDistrib (fun ξ => Growing.birth S k ξ (j+1)) (Growing.history M k j)
      (Growing.runLaw M k) (Growing.history M k j ω)) =ᵐ[Growing.runLaw M k]
      fun ω => Measure.pi (fun _ : Growing.Slot k =>
        Growing.childLaw S k (Growing.live S k ω j) (ω.2 j).1) :=
  Growing.condDistrib_birth S k j

example {n : ℕ} (k : Growing.Width n) {f : ℕ → Point d → ℝ}
    (hf : ∀ q, EvidenceBounds.BB (f q)) :
    Martingale (fun t => ∑ q ∈ Finset.range t, Growing.childInnovation S k q (f q))
      (Growing.childFiltration M k) (Growing.runLaw M k) :=
  Growing.childInnovation_martingale S k hf

variable (K : ∀ n, Growing.Width n)

-- The driving projection and record tightness only need a vanishing fraction.
example (hrev : S.Reversible) (hp : Tendsto (fun n => Growing.fraction (K n)) atTop (𝓝 0))
    (hH : 0 ≤ H) {p : ℕ} (t : Fin p → ClockInterval H)
    (g : Fin p → Point d → ℝ) (U : Fin p → ℝ → Point d → ℝ)
    (hg : ∀ i, Measurable (g i)) (hL : ∀ i, MemLp (g i) 2 M.prior)
    (hcurve : ∀ i, (∀ s ∈ Icc 0 H, Measurable (U i s)) ∧
      (∃ B : ℝ, ∀ s ∈ Icc 0 H, ∀ x, |U i s x| ≤ B) ∧ UniformTimeTest H (U i)) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i =>
      Growing.generalDrivingNoise S (t i) (g i) (U i) (K n) ω)) atTop id
      (fun n => Growing.runLaw M (K n)) (multivariateGaussian 0 (generalDrivingCovMatrix M t g U)) :=
  Growing.generalDrivingNoise_vector_clt S hrev K hp hH t g U hg hL hcurve

example (hrev : S.Reversible) (hp : Tendsto (fun n => Growing.fraction (K n)) atTop (𝓝 0))
    (hH : 0 ≤ H) {a : ℕ} (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    IsTightMeasureSet (range fun n => (Growing.runLaw M (K n)).map (fun ω =>
      ContinuousMap.pi (fun i => Growing.fixedRecordPath S (K n) (H := H) (f i) ω))) :=
  Growing.isTightMeasureSet_recordVector S hrev K hp hH f hf bf

-- Each child uses the test at the completion time of its batch.
-- The bracket counts K children per completed batch and excludes initialization.
example (hrev : S.Reversible)
    (hp : Tendsto (fun n => Growing.fraction (K n)) atTop (𝓝 0)) {H : ℝ} (hH : 0 ≤ H)
    (f g : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    (hg : ∀ s ∈ Icc 0 H, Measurable (g s)) {B : ℝ}
    (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (bg : ∀ s ∈ Icc 0 H, ∀ x, |g s x| ≤ B)
    (uf : UniformTimeTest H f) (ug : UniformTimeTest H g) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => Growing.runLaw M (K n) {ω | ∃ t : ClockInterval H, ε ≤
      |(∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) (f s) (g s)) -
        (∑ q ∈ Finset.range (Growing.completed (K n) t * Growing.width (K n)),
          (Growing.runLaw M (K n))[Growing.childInnovation S (K n) q (f (Growing.time (K n) (Growing.batchIndex (K n) q + 1))) *
            Growing.childInnovation S (K n) q (g (Growing.time (K n) (Growing.batchIndex (K n) q + 1)))
            | Growing.childFiltration M (K n) q] ω) / population n|}) atTop (𝓝 0) :=
  Growing.timeBirthBracketLLN S hrev K hp hH f g hf hg bf bg uf ug hε

example (hrev : S.Reversible) (hp : Tendsto (fun n => Growing.fraction (K n)) atTop (𝓝 0))
    (hH : 0 ≤ H) {f g : Point d → ℝ} (hf : EvidenceBounds.BB f) (hg : EvidenceBounds.BB g)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => Growing.runLaw M (K n) {ω | ∃ t : ClockInterval H, ε ≤
      |(∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) f g) -
        (∑ q ∈ Finset.range (Growing.completed (K n) t * Growing.width (K n)),
          (Growing.runLaw M (K n))[Growing.childInnovation S (K n) q f *
            Growing.childInnovation S (K n) q g | Growing.childFiltration M (K n) q] ω) /
              population n|}) atTop (𝓝 0) :=
  Growing.birthBracketLLN S hrev K hp hH hf hg hε

example {c t : ℝ}
    (hw : Tendsto (fun n => (Growing.width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 c))
    (J : ℕ → ℕ) (hJ : Tendsto (fun n => J n * Growing.fraction (K n)) atTop (𝓝 t))
    (ω : ∀ n, Growing.Noise M (K n)) :
    Tendsto (fun n => Real.sqrt (population n) *
      (Growing.recordMean S (K n) (ω n) (J n) (fun _ => 1) -
        fluidRecordMean M (Growing.time (K n) (J n)) (fun _ => 1))) atTop (𝓝 (-(t*c/2))) :=
  Growing.unit_record_shift S K ω hw J hJ

-- One unbounded width sequence. The general result also includes both centers and moments.
example : Tendsto (fun n => Growing.width (Growing.fourthRoot n)) atTop atTop :=
  Growing.fourthRoot_grows

example (hrev : S.Reversible) (hH : 0 ≤ H) {a : ℕ} (f : Fin a → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        Growing.fixedRecordPath S (Growing.fourthRoot n) (H := H) (f i) ω)) atTop id
        (fun n => Growing.runLaw M (Growing.fourthRoot n)) Q.toMeasure ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure = multivariateGaussian 0 (S.xiCovMatrix t (f ∘ i)) :=
  Growing.fixedRecordPath_clt S hrev Growing.fourthRoot Growing.fourthRoot_subcritical hH f hf bf

example (hrev : S.Reversible)
    (hw : Tendsto (fun n => (Growing.width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 0))
    (hH : 0 ≤ H) {a : ℕ} (f : Fin a → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H, ∀ i j,
      |population n * covariance (fun ω => Growing.recordAt S (K n) ω s (f i))
        (fun ω => Growing.recordAt S (K n) ω t (f j)) (Growing.runLaw M (K n)) -
        refreshXiCov M S.moves s (f i) t (f j)| < ε :=
  (Growing.recordAt_bias_covariance S hrev K hw hH f hf bf).2

-- The bias of the uncentered record is measured against the continuous fluid mean.
example (hrev : S.Reversible)
    (hw : Tendsto (fun n => (Growing.width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 0))
    (hH : 0 ≤ H) {a : ℕ} (f : Fin a → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ i,
      Real.sqrt (population n) * |(∫ ω, Growing.recordAt S (K n) ω t (f i)
        ∂Growing.runLaw M (K n)) - fluidRecordMean M t (f i)| < ε :=
  (Growing.recordAt_bias_covariance S hrev K hw hH f hf bf).1

-- The batch path here uses the interpolated discrete center.
-- The same Q works on both physical row spaces, with each algorithm's own clock.
example (hrev : S.Reversible)
    (hw : Tendsto (fun n => (Growing.width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 0))
    (hH : 0 ≤ H) {a : ℕ} (f : Fin a → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        Growing.fixedRecordPath S (K n) (H := H) (f i) ω)) atTop id
          (fun n => Growing.runLaw M (K n)) Q.toMeasure ∧
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        S.fixedRecordPath n hH (hf i) (bf i) ω)) atTop id
          (NestedSampling.runLaw M.toSamplerData) Q.toMeasure := by
  obtain ⟨Q,_,ha,_,hb,_⟩ := Growing.recordPathCLT S hrev K hw hH f hf bf
  exact ⟨Q,ha,hb⟩

-- With the discrete center only a bound on the ratio is needed.
example (hrev : S.Reversible) (hw : Growing.Wide.RootBound K)
    (hH : 0 ≤ H) {a : ℕ} (f : Fin a → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ i,
      Real.sqrt (population n) * |(∫ ω, Growing.recordAt S (K n) ω t (f i)
        ∂Growing.runLaw M (K n)) - Growing.centerAt M (K n) t (f i)| < ε :=
  (Growing.Wide.recordAt_discrete_bias_covariance S hrev K hw hH f hf bf).1

example (hrev : S.Reversible) (hw : Growing.Wide.RootBound K)
    (hH : 0 ≤ H) {a : ℕ} (f : Fin a → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        Growing.fixedRecordPath S (K n) (H := H) (f i) ω)) atTop id
          (fun n => Growing.runLaw M (K n)) Q.toMeasure ∧
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        S.fixedRecordPath n hH (hf i) (bf i) ω)) atTop id
          (NestedSampling.runLaw M.toSamplerData) Q.toMeasure := by
  obtain ⟨Q,_,ha,hb,_⟩ := Growing.Wide.recordPathCLT S hrev K hw hH f hf bf
  exact ⟨Q,ha,hb⟩

-- Every finite list of fixed bounded Borel marks on a positive horizon.
example (hrev : S.Reversible) (hp : Tendsto (fun n => Growing.fraction (K n)) atTop (𝓝 0))
    (hH : 0 < H) :
    Growing.Wide.RecordLimit S K H ↔
      ∃ C : ℝ, ∀ᶠ n in atTop, (Growing.width (K n) : ℝ) / Real.sqrt (population n) ≤ C :=
  Growing.Wide.recordPathCLT_iff S hrev K hp hH

example (hrev : S.Reversible) (hH : 0 ≤ H) :
    Growing.Wide.RecordLimit S Growing.Wide.critical H :=
  Growing.Wide.critical_recordLimit S hrev hH

example (hrev : S.Reversible) (hH : 0 < H) :
    ¬ Growing.Wide.RecordLimit S Growing.Wide.supercritical H :=
  Growing.Wide.supercritical_failure S hrev hH

-- For the explicit width of order N^(3/4) a single fixed evaluation suffices.
example (hrev : S.Reversible) (hH : 0 < H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : Point d → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧
      (∫ x, f x ∂M.prior) ≤ δ ∧ ∃ t ∈ Ioc (0:ℝ) H,
        ∀ (Q : Measure ℝ) [IsProbabilityMeasure Q], (∫ x, x ∂Q) = 0 →
          ¬ TendstoInDistribution (fun n ω => Growing.polygon S (Growing.Wide.supercritical n) ω t f)
            atTop id (fun n => Growing.runLaw M (Growing.Wide.supercritical n)) Q :=
  Growing.Wide.scalar_failure S Growing.Wide.supercritical Growing.Wide.supercritical_fraction
    hrev Growing.Wide.supercritical_unbounded hH hδ

end GrowingBatches

section TwoDeaths
open scoped Topology

-- Row zero has three labels. Both parents must be the one survivor.
example (ω : Batch.Noise M 0) (j : ℕ) :
    Batch.surviving S 0 ω j (fun _ => 1) = 1/3 := by
  rw [Batch.surviving_one]
  norm_num [Batch.fraction, population]

example (n j : ℕ) : Batch.time n j = -(j:ℝ) * Real.log (1 - 2 / population (n+1)) := by
  rw [Batch.time, Batch.step, Batch.fraction]
  ring

example (n j : ℕ) (ω : Batch.Noise M n) :
    Batch.recordMean S n ω j (fun _ => 1) = 1 + j * (2 / population (n+1)) :=
  Batch.recordMean_one S n ω j

example (n j : ℕ) :
    Batch.center M n j (cutTest M (r (Batch.time n (j+1))) (fun _ => 1)) =
      1 - 2 / population (n+1) :=
  Batch.survivor_mass M n j

example (n j : ℕ) (ω : Batch.Noise M n) (a : ℝ) :
    1 - Batch.fraction n < Batch.recordMean S n ω j (cutTest M a (fun _ => 1)) ↔
      Batch.threshold S n ω j < a :=
  Batch.strict_rank S n ω j a

-- History includes the new order. Both factors use the very same cloud.
example (n j : ℕ) :
    (fun ω => condDistrib (fun ξ => Batch.birth S n ξ (j+1)) (Batch.history M n j)
      (Batch.runLaw M n) (Batch.history M n j ω)) =ᵐ[Batch.runLaw M n]
      fun ω =>
        let P := Batch.childLaw S (Batch.live S n ω j) (ω.2 j).1
        P.prod P :=
  Batch.condDistrib_birth S n j

example (n j : ℕ) :
    let A (ω : Batch.Noise M n) := (Batch.history M n j ω, (ω.2 j).2.1)
    (fun ω => condDistrib (fun ξ => (Batch.birth S n ξ (j+1)).2) A
      (Batch.runLaw M n) (A ω)) =ᵐ[Batch.runLaw M n]
      fun ω => Batch.childLaw S (Batch.live S n ω j) (ω.2 j).1 :=
  Batch.condDistrib_snd_given_block S n j

example (hrev : S.Reversible) (hH : 0 ≤ H) :
    ∃ K : ℝ, ∀ n : ℕ, ∃ Z : Batch.Noise M n → ℝ, MemLp Z 4 (Batch.runLaw M n) ∧
      lpNorm Z 4 (Batch.runLaw M n) ≤ K ∧ ∀ ω j, Batch.time n j ≤ H →
        Real.sqrt (population (n+1)) *
          |Batch.threshold S n ω j - r (Batch.time n (j+1))| ≤ Z ω := by
  obtain ⟨K,_,h⟩ := Batch.fluctuations_bound S hrev 4 (by decide) hH
  refine ⟨K, fun n => ?_⟩
  obtain ⟨Z,_,hm,hb,hZ⟩ := h n (f := fun _ => 1) measurable_const (fun _ => by simp)
  norm_num at hm hb
  exact ⟨Z,hm,hb,fun ω j hj => (hZ ω j hj).2.1⟩

example (hrev : S.Reversible) (hH : 0 ≤ H) {f g : Point d → ℝ}
    (hf : EvidenceBounds.BB f) (hg : EvidenceBounds.BB g) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => Batch.runLaw M n {ω | ∃ t : ClockInterval H, ε ≤
      |(∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) f g) -
        (∑ j ∈ Finset.range (Batch.completed n t), (Batch.runLaw M n)[Batch.innovation S n j f *
          Batch.innovation S n j g | MeasurableSpace.comap (Batch.history M n j) inferInstance] ω) /
            population (n+1)|}) atTop (𝓝 0) :=
  Batch.birthBracketLLN S hrev hH hf hg hε

-- Initialization and each completed pair use independently specified tests.
example (hrev : S.Reversible) (hH : 0 ≤ H) {p : ℕ}
    (t : Fin p → ClockInterval H) (g : Fin p → Point d → ℝ)
    (U : Fin p → ℝ → Point d → ℝ) (hg : ∀ i, Measurable (g i))
    (hL : ∀ i, MemLp (g i) 2 M.prior)
    (hc : ∀ i, (∀ s ∈ Icc 0 H, Measurable (U i s)) ∧
      (∃ B : ℝ, ∀ s ∈ Icc 0 H, ∀ x, |U i s x| ≤ B) ∧ UniformTimeTest H (U i)) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i =>
      Batch.generalDrivingNoise S (t i) (g i) (U i) n ω)) atTop id
      (Batch.runLaw M) (multivariateGaussian 0 (generalDrivingCovMatrix M t g U)) :=
  Batch.generalDrivingNoise_vector_clt S hrev hH t g U hg hL hc

-- The backward generator subtracts the trace of f. The exceptional set can depend on f.
example (hrev : S.Reversible) {f : Point d → ℝ} (hf : EvidenceBounds.BB f) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 H), Tendsto (fun n => lpNorm (fun ω =>
      Batch.predictiveDrift S n ω (Batch.completed n s) f -
      Batch.centeredRecord S n ω (Batch.completed n s) (refreshBackwardGenerator M S.moves s f))
      2 (Batch.runLaw M n)) atTop (𝓝 0) :=
  Batch.localDriftConvergence_of_borel S hrev H hf.meas hf.bound.choose_spec

example (hrev : S.Reversible) (hH : 0 ≤ H) {f : Point d → ℝ} (hf : EvidenceBounds.BB f) :
    Tendsto (fun n => lpNorm (supError H (fun ω t =>
      Batch.integratedRecordResidual S n ω t f)) 2 (Batch.runLaw M n)) atTop (𝓝 0) :=
  Batch.integratedRecordResidual_tendsto S hrev hH hf.meas hf.bound.choose_spec

-- A constant unit mark has no fluctuation even inside a cell.
example (n : ℕ) (ω : Batch.Noise M n) (t : ℝ) :
    Batch.polygon S n ω t (fun _ => 1) = 0 := by
  simp [Batch.polygon, Batch.centeredRecord_one]

-- One nonempty list at H = 0, on the actual two-death law.
example (hrev : S.Reversible) {f : Point d → ℝ} (hf : EvidenceBounds.BB f) :
    ∃ Q : ProbabilityMeasure (LimitPaths 0 (Fin 3)),
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i : Fin 3 =>
        Batch.recordSourcePath S n (![.initial,.innovation,.record] i) f ω))
        atTop id (Batch.runLaw M) Q.toMeasure := by
  obtain ⟨Q,hQ,_⟩ := Batch.recordSourcePath_clt S hrev (le_refl (0:ℝ))
    ![.initial,.innovation,.record] (fun _ => f) (fun _ => hf.meas) (fun _ => hf.bound)
  exact ⟨Q,hQ⟩

-- One Gaussian path law on the two different sampler spaces and clocks.
example (hrev : S.Reversible) (hH : 0 ≤ H) {a : ℕ} (f : Fin a → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      (∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure = multivariateGaussian 0 (S.xiCovMatrix t (f ∘ i))) ∧
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        Batch.fixedRecordPath S n (H := H) (f i) ω)) atTop id (Batch.runLaw M) Q.toMeasure ∧
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        S.fixedRecordPath n hH (hf i) (bf i) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure := by
  obtain ⟨Q,hL,hd,_,hs,_⟩ := Batch.recordPathCLT S hrev hH f hf bf
  exact ⟨Q,hL,hd,hs⟩

example (hrev : S.Reversible) (hH : 0 ≤ H) {a : ℕ} (f : Fin a → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s t : ClockInterval H, ∀ i j,
      |population (n+1) * covariance (fun ω => Batch.recordAt S n ω s (f i))
        (fun ω => Batch.recordAt S n ω t (f j)) (Batch.runLaw M n) -
        refreshXiCov M S.moves s (f i) t (f j)| < ε :=
  (Batch.recordAt_bias_covariance S hrev hH f hf bf).2 ε hε

end TwoDeaths

example : HitComparison S := hitComparison S
example : TotalComparison S := totalComparison S
example (hrev : S.Reversible) : MarkedGramLLN S := markedGramLLN S hrev
example : S.Reversible → FamilyGramLLN S := familyGramLLN S
example : ClockFitConsistency S := clockFitConsistency S

-- Both time arguments range over [0,H], with repeated or empty mark lists.
example {m : ℕ} (hrev : S.Reversible) (hH : 0 ≤ H) (F : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (bf : ∀ i, ∃ C : ℝ, ∀ x, |F i x| ≤ C) :
    GenealogicalCovariance S H F :=
  genealogicalCovariance S hrev hH F hf bf

example (hrev : S.Reversible) :
    GenealogicalCovariance S 0 (fun i : Fin 0 => Fin.elim0 i) :=
  genealogicalCovariance S hrev le_rfl _ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

-- Fit all four reports at one level. This estimates both the Gaussian
-- covariance and N times the covariance of the actual capped reports.
example (hrev : S.Reversible) (hb : b ∈ Ico 0 H)
    (f : Point d → ℝ) (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    let Q := Report.threshold b hb f hf bf
    RowL2 M (fun n ω => ‖fittedThresholdCov S Q n ω - reportCov S Q‖) ∧
    RowL2 M (fun n ω => ‖fittedThresholdCov S Q n ω - population n • actualReportCov S Q n‖) := by
  intro Q
  exact fittedThresholdCov_matrix S hrev Q (fun i => ⟨i,rfl⟩)

-- A fitted conditional-mean block is positive semidefinite on every run.
example {p : ℕ} (Q : Fin p → Report d H) (hq : ∀ i, (Q i).kind = .threshold 2)
    (n : ℕ) (ω : Noise M.toSamplerData n) : (fittedThresholdCov S Q n ω).PosSemidef :=
  fittedThresholdCov_means_posSemidef S Q hq n ω

-- Only this contrast needs positive limiting variance.
example {p : ℕ} (hrev : S.Reversible) (hH : 0 ≤ H) (Q : Fin p → Report d H)
    (hq : ∀ i, ∃ j, (Q i).kind = .threshold j)
    (a : Fin p → ℝ) (ha : 0 < posteriorContrastVariance a (reportCov S Q)) :
    TendstoInDistribution (reportPivot S Q a (fittedThresholdCov S Q)) atTop id
      (runLaw M.toSamplerData) (gaussianReal 0 1) :=
  fittedThresholdPivot_standardNormal S hrev hH Q hq a ha

-- At one external level, mix all four rows, a total, a record and a repeat.
-- The endpoint H is allowed for both the record and the completed total.
example (hrev : S.Reversible) (hb : b ∈ Ico 0 H)
    (f g : Point d → ℝ) (hf : Measurable f) (hg : Measurable g)
    (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (bg : ∃ D : ℝ, ∀ x, |g x| ≤ D) :
    let t : ClockInterval H := ⟨H, hb.1.trans hb.2.le, le_rfl⟩
    let q := Report.threshold b hb f hf bf
    let Q : Fin 7 → Report d H := ![q 0, q 1, q 2, q 3, Report.total t g hg bg,
      Report.record t f hf bf, q 1]
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => reportValue S (Q i) n ω))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (reportCov S Q)) := by
  intro t q Q
  exact (jointCLT S hrev (hb.1.trans hb.2.le) Q).2.1

#check ParticleReview.jointCLT
#check ParticleReview.simultaneous_failure_bound
#check ParticleReview.reportCov_bilinear
#check ParticleReview.reportCov_time_time
#check ParticleReview.hitTime_covariance_split
#check ParticleReview.survival_covariance
#check ParticleReview.totalAt_gaussian
#check ParticleReview.clock_covariance_split
#check ParticleReview.family_target_split
#check ParticleReview.family_target_raw
#check ParticleReview.condExp_seedFamilySize_pow_le
#check ParticleReview.condDistrib_seedBirth
#check ParticleReview.familyGram_modulus
#check ParticleReview.summed_refresh_change
#check ParticleReview.familyGramLLN
#check ParticleReview.clockFitConsistency
#check ParticleReview.genealogicalCovariance
#check ParticleReview.genealogicalInference
#check ParticleReview.fittedThresholdContrast_ratio
#check ParticleReview.reportPivot_nonpositive
#check ParticleReview.fittedThresholdCov_fromLog
#check ParticleReview.hitSuccess_likelihood
#check ParticleReview.likelihoodCovFit_matrix
#print axioms ParticleReview.jointCLT
#print axioms ParticleReview.marked_covariance_split
#print axioms ParticleReview.clockFitConsistency
#print axioms ParticleReview.genealogicalCovariance
#print axioms ParticleReview.genealogicalInference

-- G3 uses the same seed forest for both kinds, including repeated and zero times.
example {m : ℕ} (hrev : S.Reversible) (hH : 0 ≤ H)
    (I : Fin m → G3Kind) (F : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |F i x| ≤ B) :
    JointGenealogicalCovariance S H I F :=
  jointGenealogicalCovariance S hrev hH I F hf bf

example (hrev : S.Reversible) :
    JointGenealogicalCovariance S 0 (fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i) :=
  jointGenealogicalCovariance S hrev le_rfl _ _ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

example (hrev : S.Reversible) (hH : 0 ≤ H) (f g : Point d → ℝ)
    (hf : EvidenceBounds.BB f) (hg : EvidenceBounds.BB g) :
    UniformPairL2 M H (fun n ω t u =>
      (∑ a, cutScore S n (completed n t) a ω f * totalScore S n (completed n u) a ω g) /
        population n - g3Target S .cut f .total g t u) :=
  g3Covariance_pair S hrev hH .cut .total hf.meas hg.meas hf.bound.choose_spec hg.bound.choose_spec

-- All four capped reports, a signed total at H, and a repeated probability.
example (hrev : S.Reversible) (hb : b ∈ Ico 0 H)
    (f g : Point d → ℝ) (hf : Measurable f) (hg : Measurable g)
    (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (bg : ∃ D : ℝ, ∀ x, |g x| ≤ D) :
    let t : ClockInterval H := ⟨H, hb.1.trans hb.2.le, le_rfl⟩
    let q := Report.threshold b hb f hf bf
    let Q : Fin 6 → Report d H := ![q 0, q 1, q 2, q 3, Report.total t g hg bg, q 1]
    (∀ n ω, (g3ReportCov S Q n ω).PosSemidef) ∧
    RowL2 M (fun n ω => ‖g3ReportCov S Q n ω - reportCov S Q‖) ∧
    RowL2 M (fun n ω => ‖g3ReportCov S Q n ω - population n • actualReportCov S Q n‖) := by
  intro t q Q
  refine ⟨g3ReportCov_posSemidef S Q,g3ReportCov_matrix S hrev Q ?_⟩
  intro i
  fin_cases i <;> simp [Q,q,Report.threshold,Report.total]

example {δ : ℝ} (hδ : 0 < δ) :
    TendstoInDistribution (fun n ω => (stoppedTotal M hδ n ω - M.evidence) /
      g3EvidenceSE M n (stopIndex M.toSamplerData n ω δ) ω) atTop id
      (runLaw M.toSamplerData) (gaussianReal 0 1) :=
  g3ReportedEvidence_standardNormal M hδ

open scoped BoundedContinuousFunction in
example {p : ℕ} {δ : ℝ} (hδ : 0 < δ) (F : Fin p → Point d →ᵇ ℝ) (a : Fin p → ℝ)
    (hn : ¬ ∃ c : ℝ, (fun x => ∑ i, a i * F i x) =ᵐ[M.prior] fun _ => c) :
    TendstoInDistribution (fun n ω => g3PosteriorPivot M F a n ω (stopIndex M.toSamplerData n ω δ))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) :=
  g3ReportedPosterior_nonconstant_standardNormal M F hδ a hn

#check ParticleReview.familyTotal_one_seed
#check ParticleReview.totalScore_const
#check ParticleReview.g3Gram_zero
#check ParticleReview.g3Covariance_matrix
#check ParticleReview.markedGenealogicalCovariance
#check ParticleReview.g3StoppedCov_matrix
#check ParticleReview.g3ReportedEvidenceVariance_ratio
#check ParticleReview.g3ReportedPosteriorCov_norm_consistent
#print axioms ParticleReview.jointGenealogicalCovariance
#print axioms ParticleReview.jointGenealogicalInference
#print axioms ParticleReview.g3ReportedEvidence_standardNormal
#print axioms ParticleReview.g3ReportedPosterior_nonconstant_standardNormal

-- The log calculation itself uses no model, transition kernel or true level mass.
example {p n : ℕ} (rows : Fin p → G3LogRow n) : (g3CovFromLog rows).PosSemidef :=
  g3CovFromLog_posSemidef rows

#check ParticleReview.g3ReportCov_fromLog

-- Fix the terminal time and take the supremum over reset times before integration.
example (hrev : S.Reversible) {t C D : ℝ} (ht : 0 ≤ t)
    {f g : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    UniformRowL2 M t (fun n ω l => splitPairs S n ω l t f g - splitIntegral S l t f g) :=
  splitTimeGenealogy S hrev ht hf hg bf bg

example (hrev : S.Reversible) {t : ℝ} (ht : 0 < t) :
    UniformRowL2 M t (fun n ω l => splitProfile S n ω l t - splitProfileLimit S l t) :=
  splitProfile_uniform S hrev ht

#check ParticleReview.differentCov_hit
#check ParticleReview.differentCov_gaussian
#check ParticleReview.familyMeanSubstitution_rate
#check ParticleReview.g3FounderConcentration_rate
#check ParticleReview.SeedAudit.mixture_ever_cross
#check ParticleReview.occupancy_empty_bound
#print axioms ParticleReview.splitTimeGenealogy_integral
#print axioms ParticleReview.differentCov_gaussian
#print axioms ParticleReview.SeedAudit.mixture_ever_cross
#check ParticleReview.splitProfileLimit_survival

-- E2. The initial cloud supplies D(0) in addition to the birth integral.
open scoped Topology in
example {x : Point d} (hx : M.V x = 0) :
    Tendsto (fun b => r b * xiCov M b (cutTest M (r b) (fun _ => 1))
      b (cutTest M (r b) (fun _ => 1))) atTop
      (𝓝 (rareDecay M x 0 + ∫ s in Ioi (0:ℝ), r s * rareDecay M x s)) ∧
    rareCoefficient M x ∈ Ioo 0 2 :=
  ⟨rareThreshold_limit M hx,rareCoefficient_mem_Ioo M x⟩

-- Each inner limit is over the physical rows at fixed b with fixed cap b+1.
open scoped Topology in
example {x : Point d} (hx : M.V x = 0) :
    Tendsto (fun b => r b * limUnder atTop (fun n => population n *
      covariance (survival (.gaussian M) (b+1) b n) (survival (.gaussian M) (b+1) b n)
        (runLaw M.toSamplerData n) / (r b)^2)) atTop (𝓝 (rareCoefficient M x)) :=
  rareSurvival_iterated M hx (fun b => b+1) (fun b _ => lt_add_one b)

#check ParticleReview.rareClock_iterated
#check ParticleReview.rareHit_iterated
#print axioms ParticleReview.rareThreshold_limit
#print axioms ParticleReview.rareClock_iterated
#print axioms ParticleReview.rareSurvival_iterated
#print axioms ParticleReview.mirrorDensity_integral
#print axioms ParticleReview.mirrorRight_derivative_gap

-- T = n+1 below. Each inner level limit holds T fixed.
open scoped Topology in
example {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun n => liminf (scaleRatio M σ n) atTop) atTop (𝓝 1) ∧
    Tendsto (fun n => limsup (scaleRatio M σ n) atTop) atTop (𝓝 1) :=
  scaledGaussian_ideal M hσ

example : ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ σ : ℝ in atTop, ∃ C : ℝ, 0 < C ∧
    ∀ᶠ b : ℝ in atTop, C * Real.exp (γ*b) ≤ scaledGaussianVariance M σ b :=
  scaledGaussian_large M

-- On a physical row n, the population is n+2. The fit omits one label.
example (c C κ : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    {n : ℕ} (k : ℕ) (X : Label n → Point d) (o : OrderCode n) :
    (clippedMatrix M c C κ k X o).PosDef :=
  clippedMatrix_posDef M c C κ hc hcC k X o

example (σ κ : ℝ) :
    clippedRule M (σ^2) (σ^2) κ = oracleRule M (σ^2) (σ^2) κ :=
  clippedRule_eq_oracle M κ σ

#check ParticleReview.scaledGaussian_eventually
#check ParticleReview.clippedBirth_law
#check ParticleReview.clippedBirth_predict
#print axioms ParticleReview.scaledGaussian_ideal
#print axioms ParticleReview.scaledGaussian_large
#print axioms ParticleReview.clippedBirth_law
#print axioms ParticleReview.clippedBirth_fluid_error

-- Fixed compact interval, both algorithms on their own rows, including H = 0.
section
variable {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) (κ : ℝ) (hH : 0 ≤ H)
include hc hcC hH

example :
    AdaptiveBounds (clippedRule M c C κ) (clippedFamily M hc hcC hH) H ∧
    AdaptiveBounds (oracleRule M c C κ) (clippedFamily M hc hcC hH) H :=
  ⟨clippedBounds M hc hcC κ hH, oracleBounds M hc hcC κ hH⟩

example : ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Fin 2 → Point d → ℝ), (∀ i, Measurable (F i)) →
    (∀ i x, |F i x| ≤ 1) → ∀ j n : ℕ,
      let X := (clippedRule M c C κ).wordOrbitSource (clippedFamily M hc hcC hH) F j n H
      MemLp X 4 (runLaw M.toSamplerData n) ∧
      lpNorm X 4 (runLaw M.toSamplerData n) ≤ B * ((j:ℝ)+1)^2 := by
  simpa only [Nat.cast_ofNat] using (clippedBounds M hc hcC κ hH).source 2 4 (by decide)

open scoped Topology in
example {f : Point d → ℝ} (hf : EvidenceBounds.BB f) :
    Tendsto (fun n => lpNorm ((clippedRule M c C κ).predictionMax c C κ n H f) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) :=
  (clippedPrediction_limit M hc hcC κ hH hf).2

open scoped Topology in
example (f : ℕ → ℕ → Point d → ℝ) (hf : ∀ n k, Measurable (f n k))
    {B : ℝ} (hb : ∀ n k x, |f n k x| ≤ B) :
    Tendsto (fun n => lpNorm (predictionSum M c C κ H n (f n)) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) :=
  (clippedPrediction_array M hc hcC κ hH f hf hb).2

open scoped Topology in
example {m : ℕ} (F : Fin m → Point d → ℝ) (hf : ∀ i, Measurable (F i))
    (hb : ∀ i, ∃ B : ℝ, ∀ x, |F i x| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    let D := M.toSamplerData
    let A := clippedRule M c C κ
    Tendsto (fun n => runLaw D n {ω | ∃ i j, ∃ t : ClockInterval H, ε ≤
      |(∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) (F i) (F j)) -
        (∑ k ∈ Finset.range (completed n t), (runLaw D n)[A.birthInnovation n k (F i) *
          A.birthInnovation n k (F j) | completedFiltration D n k] ω) / population n|})
      atTop (𝓝 0) :=
  (clippedRule M c C κ).completedBirthBracketLLN_finite (clippedFamily M hc hcC hH)
    (clippedEnvelope M hc hcC κ hH) (clippedSelects M hc hcC κ hH) hH F hf hb hε
end

#check ParticleReview.AdaptiveRule.survivorError_L1
#check ParticleReview.clippedMatrix_uniform
#check ParticleReview.AdaptiveRule.completedBorelTimeBirthBracketLLN_right
#print axioms ParticleReview.clippedBounds
#print axioms ParticleReview.oracleBounds
#print axioms ParticleReview.clippedMatrix_uniform
#print axioms ParticleReview.clippedPrediction_limit
#print axioms ParticleReview.clippedPrediction_array
#print axioms ParticleReview.AdaptiveRule.completedBirthBracketLLN_finite

-- One law gives the covariance and the moments on both original rows.
example {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) (κ : ℝ) (hH : 0 ≤ H)
    {m : ℕ} (f : Fin m → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin m)),
      (∀ (s t : ClockInterval H) (u v : Fin m), covEntry Q.toMeasure pathValue s u t v =
        oracleXiCov M c C κ s (f u) t (f v)) ∧
      ∀ A : AdaptiveRule M, A = clippedRule M c C κ ∨ A = oracleRule M c C κ →
        TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
          A.fixedRecordPath n hH (hf i) (bf i) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure ∧
        ProjectedPathMoments H (runLaw M.toSamplerData)
          (fun n ω t i => A.centeredRecord n ω t (f i)) Q
          (fun s i t j => oracleXiCov M c C κ s (f i) t (f j)) := by
  obtain ⟨Q,hL,both⟩ := commonGaussianRecordPathLaw_with_moments M hc hcC κ hH f hf bf
  exact ⟨Q,covEntry_of_record_evaluations M κ hc hcC hH f hf bf Q hL,both⟩

-- Fix the terminal mass before taking the population limit.
open scoped Topology in
example {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) (hb : 0 ≤ b) :
    let f := cutTest M (r b) (fun _ => 1)
    Tendsto (fun n => population n * variance (fun ω =>
      (clippedRule M (σ^2) (σ^2) κ).recordAt n ω b f) (runLaw M.toSamplerData n))
      atTop (𝓝 (scaledGaussianVariance M σ b)) := by
  intro f
  have he := (oracleXiCov_strict_unit M (σ^2) (σ^2) κ hb).symm.trans
    (oracleXiCov_equal_clip_strict_unit M κ hσ.le hb)
  rw [← he]
  exact (clippedRule M (σ^2) (σ^2) κ).strictUnitRecord_variance κ
    (sq_pos_of_pos hσ) le_rfl (.inl rfl) hb

#check ParticleReview.AdaptiveRule.integratedRecordResidual_tendsto_of_borel
#check ParticleReview.AdaptiveRule.centeredRecord_vector_clt_of_borel
#check ParticleReview.commonGaussianRecordPathLaw_with_moments
#print axioms ParticleReview.commonGaussianRecordPathLaw
#print axioms ParticleReview.commonGaussianRecordPathLaw_with_moments
#print axioms ParticleReview.AdaptiveRule.recordAt_bias_covariance
#print axioms ParticleReview.AdaptiveRule.strictUnitRecord_variance

-- The same law works for both algorithms, both path topologies and both
-- sets of moments. The list mixes records of 1 and L with their strict
-- moving cuts and repeats the unit cut. Check a record/cut cross term.
example {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) (κ : ℝ) (hH : 0 ≤ H) :
    let one : RecordCutTest d := ⟨fun _ => 1,measurable_const,⟨1,by simp⟩,false⟩
    let L : RecordCutTest d := ⟨M.likelihood,M.toSamplerData.likelihood_measurable,
      ⟨1,fun x => (abs_of_pos (M.likelihood_pos x)).le.trans (M.likelihood_le_one x)⟩,false⟩
    let F := ![one,L,{one with moving := true},{L with moving := true},{one with moving := true}]
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin 5)),
      (∀ s t : ClockInterval H, covEntry Q.toMeasure pathValue s 1 t 2 =
        oracleXiCov M c C κ s M.likelihood t (cutTest M (r t) (fun _ => 1))) ∧
      (clippedRule M c C κ).RecordCutPathCLT c C κ F Q ∧
      (oracleRule M c C κ).RecordCutPathCLT c C κ F Q := by
  intro one L F
  obtain ⟨Q,hL,both⟩ := commonGaussianRecordCutPathLaw_with_moments M hc hcC κ hH F
  exact ⟨Q,fun s t => covEntry_of_recordCut_evaluations M κ hc hcC F hH Q hL s t 1 2,
    both _ (.inl rfl), both _ (.inr rfl)⟩

-- Unpack both path limits and the two moment packages through the public import.
example {a : ℕ} {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) (κ : ℝ) (hH : 0 ≤ H)
    (F : Fin a → RecordCutTest d) :
    let K := fun s i t j => oracleXiCov M c C κ s ((F i).test M s) t ((F j).test M t)
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      RecordCutEvaluations M c C κ F Q ∧
      ∀ A : AdaptiveRule M, A = clippedRule M c C κ ∨ A = oracleRule M c C κ →
        J1Weak H (runLaw M.toSamplerData) Q.toMeasure (A.recordCutValue F) pathValue ∧
        UniformWeak H (runLaw M.toSamplerData) Q.toMeasure
          (fun n ω => polygon H (n+2) (A.recordCutValue F n ω)) pathValue ∧
        ProjectedPathMoments H (runLaw M.toSamplerData) (A.recordCutValue F) Q K ∧
        ProjectedPathMoments H (runLaw M.toSamplerData) (A.recordCutPolygon F H) Q K := by
  intro K
  obtain ⟨Q,hL,both⟩ := commonGaussianRecordCutPathLaw_with_moments M hc hcC κ hH F
  refine ⟨Q,hL,fun A hA => ?_⟩
  have h := both A hA
  exact ⟨h.raw,h.uniform,h.rawMoments,h.polygonMoments⟩

example {c : ℝ} (hc : 0 < c) (κ : ℝ) :
    let F : Fin 0 → RecordCutTest d := Fin.elim0
    ∃ Q : ProbabilityMeasure (LimitPaths 0 (Fin 0)),
      RecordCutEvaluations M c c κ F Q ∧
      (oracleRule M c c κ).RecordCutPathCLT c c κ F Q := by
  intro F
  obtain ⟨Q,hL,both⟩ := commonGaussianRecordCutPathLaw_with_moments M hc le_rfl κ le_rfl F
  exact ⟨Q,hL,both _ (.inr rfl)⟩

#check ParticleReview.commonGaussianRecordCutPathLaw_with_moments
#print axioms ParticleReview.commonGaussianRecordCutPathLaw
#print axioms ParticleReview.commonGaussianRecordCutPathLaw_with_moments
#print axioms ParticleReview.AdaptiveRule.recordCut_bias_covariance
#print axioms ParticleReview.AdaptiveRule.tendsto_lpNorm_movingCutJumpMax
#print axioms ParticleReview.AdaptiveRule.recordCutPolygon_bias_covariance

-- Physical comparisons take the time supremum on each original run.
section
variable {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) (κ : ℝ) (hH : 0 ≤ H)
  (A : AdaptiveRule M) (hA : A = clippedRule M c C κ ∨ A = oracleRule M c C κ)
include hc hcC hA

example : A.PositiveCutoffs := A.physical_positiveCutoffs κ hc hcC hA

include hH

example (h : CutoffKind) :
    let U := fun n ω t => A.centeredRecord n ω t (cutTest M (r t) (fun _ => 1))
    VanishesInL2 M H (fun n ω t => Real.sqrt (population n) *
        (A.cutoffAt h n ω t - r t) + r t * U n ω t) ∧
    VanishesInL2 M H (fun n ω t => Real.sqrt (population n) *
        (-Real.log (A.cutoffAt h n ω t) - t) - U n ω t) :=
  A.physicalMassAndClock κ hc hcC hA hH h

example (p : ℕ) (hp : 0 < p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (h : CutoffKind) n,
      let E := supError H (fun ω t => A.scaledLogClock h n ω t + A.scaledMass h n ω t / r t)
      MemLp E p (runLaw M.toSamplerData n) ∧
      lpNorm E p (runLaw M.toSamplerData n) ≤ B / Real.sqrt (population n) :=
  A.logTaylor_moment κ hc hcC hA hH p hp

example {a : ℕ} (F : Fin a → PhysicalTest d) :
    PhysicalScaleLimits M c C κ H F (A.physicalObservation F) ∧
    PhysicalScaleLimits M c C κ H F (fun n ω => polygon H (n+2) (A.physicalObservation F n ω)) :=
  ⟨A.physical_bias_covariance κ hc hcC hA hH F,
    A.physicalPolygon_bias_covariance κ hc hcC hA hH F⟩
end

-- Both clocks and both masses are on the same path as the historical entries.
-- Check the sign and the time argument in a mass/clock cross-covariance.
example {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) (κ : ℝ) (hH : 0 ≤ H) :
    let L : RecordCutTest d := ⟨M.likelihood,M.toSamplerData.likelihood_measurable,
      ⟨1,fun x => (abs_of_pos (M.likelihood_pos x)).le.trans (M.likelihood_le_one x)⟩,false⟩
    let F : Fin 7 → PhysicalTest d := ![.recordCut L,.recordCut {L with moving := true},
      .mass .current,.mass .revealed,.logClock .current,.logClock .revealed,.mass .current]
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin 7)),
      (∀ s t : ClockInterval H, covEntry Q.toMeasure pathValue s 2 t 5 =
        -r s * oracleXiCov M c C κ s (cutTest M (r s) (fun _ => 1))
          t (cutTest M (r t) (fun _ => 1))) ∧
      (clippedRule M c C κ).PhysicalPathCLT c C κ F Q ∧
      (oracleRule M c C κ).PhysicalPathCLT c C κ F Q := by
  intro L F
  obtain ⟨Q,hL,both⟩ := commonGaussianPhysicalPathLaw_with_moments M hc hcC κ hH F
  refine ⟨Q,fun s t => ?_,both _ (.inl rfl),both _ (.inr rfl)⟩
  rw [hL.covariance,physicalCov]
  change -r s * 1 * _ = _
  rw [mul_one]
  rfl

example {c : ℝ} (hc : 0 < c) (κ : ℝ) :
    let F : Fin 0 → PhysicalTest d := Fin.elim0
    ∃ Q : ProbabilityMeasure (LimitPaths 0 (Fin 0)), PhysicalEvaluations M c c κ F Q ∧
      (oracleRule M c c κ).PhysicalPathCLT c c κ F Q := by
  intro F
  obtain ⟨Q,hL,both⟩ := commonGaussianPhysicalPathLaw_with_moments M hc le_rfl κ le_rfl F
  exact ⟨Q,hL,both _ (.inr rfl)⟩

-- Population first at fixed b, on the physical log clock itself.
open scoped Topology in
example {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) (hb : 0 ≤ b) (h : CutoffKind) :
    let A := clippedRule M (σ^2) (σ^2) κ
    Tendsto (fun n => population n * variance (fun ω => -Real.log (A.cutoffAt h n ω b))
      (runLaw M.toSamplerData n)) atTop (𝓝 (scaledGaussianVariance M σ b)) := by
  intro A
  have he := (oracleXiCov_strict_unit M (σ^2) (σ^2) κ hb).symm.trans
    (oracleXiCov_equal_clip_strict_unit M κ hσ.le hb)
  rw [← he]
  exact A.logClock_variance κ (sq_pos_of_pos hσ) le_rfl (.inl rfl) hb h

#check ParticleReview.AdaptiveRule.initialMass_gap_moment
#check ParticleReview.AdaptiveRule.initialMass_clock_moments
#check ParticleReview.AdaptiveRule.cutoffPolygon_comparison
#check ParticleReview.AdaptiveRule.interpolatedClock_comparison
#print axioms ParticleReview.AdaptiveRule.physicalMassAndClock
#print axioms ParticleReview.AdaptiveRule.logTaylor_moment
#print axioms ParticleReview.commonGaussianPhysicalPathLaw_with_moments
#print axioms ParticleReview.AdaptiveRule.physical_bias_covariance
#print axioms ParticleReview.AdaptiveRule.physicalPolygon_bias_covariance
#print axioms ParticleReview.AdaptiveRule.logClock_variance

-- Equality at the last permitted event is still a miss, with the capped fallback.
example (A : AdaptiveRule M) (n : ℕ) (ω : Noise M.toSamplerData n)
    (he : A.currentMass n ω (completed n H) = r b) :
    A.hitSuccess H b n ω = false ∧ A.hit H b n ω = completed n H := by
  refine ⟨by simp [AdaptiveRule.hitSuccess,he], le_antisymm (A.hit_le H b n ω) ?_⟩
  exact le_of_not_gt fun h => (lt_irrefl _) ((A.lt_hit_iff H b n ω _).mpr
    ⟨h,he.ge.trans (A.antitone_currentMass n ω h.le)⟩)

example (A : AdaptiveRule M) (n : ℕ) (ω : Noise M.toSamplerData n)
    (h : A.currentMass n ω (completed n H) < r b) :
    A.hitSuccess H b n ω = true ∧
    A.recordAt n ω (A.hitTime H b n ω) (cutTest M (r b) (fun _ => 1)) = 1 :=
  ⟨(A.hitSuccess_iff H b n ω).mpr ⟨_,le_rfl,h⟩,A.recordAt_hit_one H b n ω h⟩

section
open scoped Topology
variable {c C B : ℝ} (hc : 0 < c) (hcC : c ≤ C) (κ : ℝ)
  (A : AdaptiveRule M) (hA : A = clippedRule M c C κ ∨ A = oracleRule M c C κ)
include hc hcC hA

-- The same physical run enters the index and the interpolated unit and marked cuts.
example (hB : 0 ≤ B) (hBH : B < H) (f : Point d → ℝ)
    (hf : Measurable f) (bf : ∃ D : ℝ, ∀ x, |f x| ≤ D) (i : Fin 4) :
    UniformRowL2 M B (fun n ω b =>
      let j := A.hit H b n ω
      let p := A.survival H b n ω
      let l := A.liveMean n ω j f
      let m := fluidLiveMean M b f
      let u := A.unitCutValue n ω b
      let z := A.centeredRecord n ω b (cutTest M (r b) f)
      let s := Real.sqrt (population n)
      if i = 0 then s * (A.hitTime H b n ω - b) + u
      else if i = 1 then s * (p - r b) - r b * u
      else if i = 2 then s * (l - m) - (z - m * u)
      else s * (p * l - r b * m) - r b * z) :=
  A.hitComparison κ hc hcC hA hB hBH hf bf i

example (hH : 0 < H) (p : ℕ) (hp : 0 < p) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n,
      (runLaw M.toSamplerData n).real {ω | ∃ b ∈ Icc (0:ℝ) 0, A.hitSuccess H b n ω = false} ≤
        D / Real.sqrt (population n)^p :=
  A.simultaneous_failure_bound κ hc hcC hA le_rfl hH p hp

example (hb : b ∈ Ico 0 H) (h : CutoffKind) :
    Tendsto (fun n => population n * covariance (A.hitTime H b n)
      (fun ω => -Real.log (A.cutoffAt h n ω b)) (runLaw M.toSamplerData n)) atTop
      (𝓝 (-scaleClockVariance (fun u => gaussianSchedule M (oracleFit M c C κ u)) b)) := by
  rw [← oracleXiCov_strict_unit M c C κ hb.1]
  exact A.hitTime_logClock_covariance κ hc hcC hA hb ⟨hb.1,hb.2.le⟩ h
end

-- All four reports, a repeated survival entry, and ordinary observations up to H.
example {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) (κ : ℝ) (hb : b ∈ Ico 0 H)
    (g : RecordCutTest d) :
    let q := AdaptiveReport.threshold b hb g.mark g.measurable g.bounded
    let t : ClockInterval H := ⟨H,hb.1.trans hb.2.le,le_rfl⟩
    let F : Fin 8 → AdaptiveReport d H := ![q 0,q 1,q 2,q 3,q 1,
      .physical t (.recordCut g),.physical t (.mass .current),.physical t (.logClock .revealed)]
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin 8)),
      AdaptiveReportLaw M c C κ F Q ∧ (clippedRule M c C κ).ReportCLT c C κ F Q ∧
      (oracleRule M c C κ).ReportCLT c C κ F Q := by
  intro q t F
  obtain ⟨Q,hL,both⟩ := commonGaussianReportLaw_with_moments M hc hcC κ t.2.1 F
  exact ⟨Q,hL,both _ (.inl rfl),both _ (.inr rfl)⟩

example {c : ℝ} (hc : 0 < c) (κ : ℝ) :
    let F : Fin 0 → AdaptiveReport d 0 := Fin.elim0
    ∃ Q : ProbabilityMeasure (LimitPaths 0 (Fin 0)),
      AdaptiveReportLaw M c c κ F Q ∧ (oracleRule M c c κ).ReportCLT c c κ F Q := by
  intro F
  obtain ⟨Q,hL,both⟩ := commonGaussianReportLaw_with_moments M hc le_rfl κ le_rfl F
  exact ⟨Q,hL,both _ (.inr rfl)⟩

open scoped Topology in
example {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) (hb : b ∈ Ico 0 H) :
    let A := clippedRule M (σ^2) (σ^2) κ
    Tendsto (fun n => population n * variance (A.survival H b n)
      (runLaw M.toSamplerData n) / (r b)^2) atTop (𝓝 (scaledGaussianVariance M σ b)) :=
  thresholdVariance_population M κ hσ .relativeSurvival hb

#check ParticleReview.AdaptiveRule.hitComparison
#check ParticleReview.commonGaussianReportLaw_with_moments
#print axioms ParticleReview.AdaptiveRule.simultaneous_failure_bound
#print axioms ParticleReview.AdaptiveRule.hitComparison
#print axioms ParticleReview.commonGaussianReportLaw_with_moments
#print axioms ParticleReview.AdaptiveRule.hitTime_variance
#print axioms ParticleReview.AdaptiveRule.survival_relative_variance
#print axioms ParticleReview.thresholdRatio_eventually
#print axioms ParticleReview.thresholdRatio_ideal
#print axioms ParticleReview.thresholdVariance_large

-- The raw survivor fit uses the identity at singularity, even on the
-- one-survivor row. Both logs have positive arguments almost surely.
section
variable {κ : ℝ}

include M in
example (hκ : 0 < κ) (X : Fin 1 → Point d) : rawFit κ 0 X = 1 := by
  let : NeZero d := ⟨by have := M.dim; omega⟩
  rw [rawFit_eq_ite_det hκ,empiricalCov_singleton,Matrix.det_zero,ite_eq_left rfl]

example (hκ : 0 < κ) :
    (rawRule M κ).PositiveCutoffs ∧ (rawOracleRule M κ).PositiveCutoffs :=
  ⟨rawRule_positiveCutoffs M κ,rawOracleRule_positiveCutoffs M hκ⟩

open scoped Topology in
example (hκ : 0 < κ) (hH : 0 ≤ H) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧
      Tendsto (fun n => (runLaw M.toSamplerData n).real (clipActivation M c C κ H n))
        atTop (𝓝 0) ∧
      ∀ n ω, ω ∉ clipActivation M c C κ H n →
        (rawRule M κ).birth n ω (completed n H + 1) =
          (clippedRule M c C κ).birth n ω (completed n H + 1) := by
  obtain ⟨c,C,h⟩ := rawBand_exists M hκ H
  exact ⟨c,C,h.pos,h.lt,h.activation_tendsto hH,fun _ _ ha => (h.agreement ha).birth _ le_rfl⟩

-- Fixed records use the actual time-dependent fluid centre, including
-- inside a cell. The original continuous path itself converges uniformly in law.
example (hκ : 0 < κ) (hH : 0 ≤ H) (g : RecordCutTest d) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin 1)),
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun _ : Fin 1 =>
        (rawRule M κ).fixedRecordPath n hH g.measurable g.bounded ω)) atTop id
        (runLaw M.toSamplerData) Q.toMeasure ∧
      ∀ t : Fin 2 → ClockInterval H,
        (Q.map (pathEvaluation t (fun _ => 0))).toMeasure =
          multivariateGaussian 0 (fun u v => rawXiCov M κ (t u) g.mark (t v) g.mark) := by
  obtain ⟨Q,he,both⟩ := commonRawGaussianRecordPathLaw M hκ hH (fun _ : Fin 1 => g.mark)
    (fun _ => g.measurable) (fun _ => g.bounded)
  exact ⟨Q,both _ (.inl rfl),fun t => he 2 t (fun _ => 0)⟩

example (hκ : 0 < κ) (hH : 0 ≤ H) (g : RecordCutTest d) :
    let F : Fin 6 → PhysicalTest d :=
      ![.recordCut {g with moving := false},.recordCut {g with moving := true},
        .mass .current,.mass .revealed,.logClock .current,.logClock .revealed]
    let A := rawRule M κ
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin 6)),
      (∀ s t : ClockInterval H, covEntry Q.toMeasure pathValue s 3 t 4 =
        -r s * rawXiCov M κ s (cutTest M (r s) (fun _ => 1))
          t (cutTest M (r t) (fun _ => 1))) ∧
      J1Weak H (runLaw M.toSamplerData) Q.toMeasure (A.physicalValue F) pathValue ∧
      UniformWeak H (runLaw M.toSamplerData) Q.toMeasure (A.physicalPolygon F H) pathValue ∧
      (rawOracleRule M κ).PhysicalPathWeak F Q := by
  intro F A
  obtain ⟨Q,hL,both⟩ := commonRawGaussianPhysicalPathLaw M hκ hH F
  have h := both A (.inl rfl)
  refine ⟨Q,fun s t => ?_,h.raw,h.uniform,both _ (.inr rfl)⟩
  rw [hL.covariance,rawPhysicalCov]
  change -r s * 1 * _ = _
  rw [mul_one]
  rfl

-- All four capped reports retain their common law with a physical clock
-- and a repeated clearance time. The cross term carries a minus sign.
example (hκ : 0 < κ) (hb : b ∈ Ico 0 H) (g : RecordCutTest d) :
    let t : ClockInterval H := ⟨b,hb.1,hb.2.le⟩
    let q := AdaptiveReport.threshold b hb g.mark g.measurable g.bounded
    let F : Fin 6 → AdaptiveReport d H :=
      ![q 0,q 1,q 2,q 3,.physical t (.logClock .current),q 0]
    let f := cutTest M (r b) (fun _ => 1)
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin 6)),
      (∫ w, AdaptiveReport.evaluation F w 0 * AdaptiveReport.evaluation F w 4 ∂Q.toMeasure) =
        -rawXiCov M κ b f b f ∧
      TendstoInDistribution (fun n ω i => (rawRule M κ).reportValue (F i) n ω)
        atTop (AdaptiveReport.evaluation F) (runLaw M.toSamplerData) Q.toMeasure ∧
      (rawOracleRule M κ).ReportWeak F Q := by
  intro t q F f
  obtain ⟨Q,hL,both⟩ := commonRawGaussianReportLaw M hκ (hb.1.trans hb.2.le) F
  refine ⟨Q,?_,(both _ (.inl rfl)).joint,both _ (.inr rfl)⟩
  rw [hL.second,AdaptiveReport.rawCov,rawPhysicalCov]
  change -1 * 1 * (1 * 1 * rawXiCov M κ b f b f) = _
  ring

example (hκ : 0 < κ) :
    let F : Fin 0 → AdaptiveReport d 0 := Fin.elim0
    ∃ Q : ProbabilityMeasure (LimitPaths 0 (Fin 0)),
      RawReportLaw M κ F Q ∧ (rawRule M κ).ReportWeak F Q := by
  intro F
  obtain ⟨Q,hL,both⟩ := commonRawGaussianReportLaw M hκ le_rfl F
  exact ⟨Q,hL,both _ (.inl rfl)⟩

end

#print axioms ParticleReview.rawFallback_tendsto
#print axioms ParticleReview.rawMatrix_uniform
#print axioms ParticleReview.rawFailure_tendsto
#print axioms ParticleReview.commonRawGaussianRecordPathLaw
#print axioms ParticleReview.commonRawGaussianPhysicalPathLaw
#print axioms ParticleReview.commonRawGaussianReportLaw

section
open scoped MatrixOrder Topology Matrix.Norms.L2Operator
variable (M : Model d) {κ c C δ ε : ℝ}

-- The spectral constants come before the terminal level and attempt count.
example (hc : 0 < c) (hcC : c ≤ C) :
    ∃ δ ε, ∀ k, MatrixScaleBounds (scaleAttempts M k) c C δ ε := by
  obtain ⟨δ,ε,h⟩ := matrixScaleBounds_exists M hc hcC
  exact ⟨δ,ε,matrixScaleBounds_attempts M h⟩

example (B : ℝ → Matrix (Fin d) (Fin d) ℝ) (hc : 0 < c) (hB : Measurable B)
    (hb : MatrixScaleBand B c C) (hs : MatrixScaleBounds M c C δ ε)
    (hmix : (1-ε)^M.T < 1/2) :
    let R := fun b => matrixGaussianVariance M B b / b
    1 < 1/(1-2*δ^M.T) ∧ 1/(1-2*δ^M.T) ≤ liminf R atTop ∧
      liminf R atTop ≤ limsup R atTop ∧ limsup R atTop ≤ 1/(1-2*(1-ε)^M.T) :=
  matrixGaussian_growth M hc hB hb hs hmix

-- The variance includes the initial contribution, which vanishes at b = 0.
example (κ : ℝ) : rawGaussianVariance M κ 0 = 0 := by
  have hm : Measurable (fun s => κ • oracleCov M s) :=
    ((continuous_const (y := κ)).smul (continuous_oracleCov M)).measurable
  rw [rawXiCov_strict_unit M κ le_rfl, matrixGaussianVariance,
    scaleClock_excess _ (gaussianSchedule_measurable M hm)
      (fun _ => gaussianSchedule_reversible M _) le_rfl]
  simp

example (hb : 0 ≤ b) (κ : ℝ) :
    let f := cutTest M (r b) (fun _ => 1)
    rawXiCov M κ b f b f = matrixGaussianVariance M (fun u => κ • oracleCov M u) b :=
  rawXiCov_strict_unit M κ hb

example (hκ : 0 < κ) :
    Tendsto (fun n => liminf (rawScaleRatio M κ n) atTop) atTop (𝓝 1) ∧
    Tendsto (fun n => limsup (rawScaleRatio M κ n) atTop) atTop (𝓝 1) :=
  rawGaussian_ideal M hκ
end

#print axioms ParticleReview.matrixGaussian_growth
#print axioms ParticleReview.rawGaussian_eventually
#print axioms ParticleReview.rawGaussian_large

section
open scoped Topology
variable (M : Model d) {κ : ℝ} (hκ : 0 < κ)
include hκ

-- The lower comparison floor is fixed before the requested decay power.
example (hH : 0 ≤ H) :
    ∃ m : ℝ, 0 < m ∧ ∀ D : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (runLaw M.toSamplerData n).real
        {ω | ¬ (rawRule M κ).PrefixAgreement (floorRule M κ m) ω (completed n H)} ≤
          C / population n ^ D :=
  raw_floor_agreement_rate M hκ hH

-- The empirical moment law applies even at zero horizon.
example (g : RecordCutTest d) :
    ∃ Q : ProbabilityMeasure (LimitPaths 0 (Fin 1)),
      ProjectedPathMoments 0 (runLaw M.toSamplerData)
        (fun n ω t _ => (rawRule M κ).centeredRecord n ω t g.mark) Q
        (fun s _ t _ => rawXiCov M κ s g.mark t g.mark) := by
  obtain ⟨Q,_,both⟩ := commonRawGaussianRecordPathLaw_with_moments M hκ le_rfl
    (fun _ : Fin 1 => g.mark) (fun _ => g.measurable) (fun _ => g.bounded)
  exact ⟨Q,(both _ (.inl rfl)).2⟩

-- Uniform actual covariances of the raw paths and their polygons.
example (hH : 0 ≤ H) {a : ℕ} (F : Fin a → PhysicalTest d) :
    let A := rawRule M κ
    RawPhysicalScaleLimits M κ H F (A.physicalObservation F) ∧
    RawPhysicalScaleLimits M κ H F
      (fun n ω => polygon H (n+2) (A.physicalObservation F n ω)) := by
  obtain ⟨_,_,both⟩ := commonRawGaussianPhysicalPathLaw_with_moments M hκ hH F
  have h := both _ (.inl rfl)
  exact ⟨h.bias_covariance,h.polygon_bias_covariance⟩

-- A repeated coordinate gives an actual fourth moment on the capped row.
example (hb : b ∈ Ico 0 H) (g : RecordCutTest d) :
    let F := AdaptiveReport.threshold b hb g.mark g.measurable g.bounded
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin 4)),
      (rawOracleRule M κ).RawReportCLT κ F Q ∧
      Tendsto (fun n => ∫ ω, ((rawRule M κ).reportValue (F 2) n ω)^4
        ∂runLaw M.toSamplerData n) atTop
        (𝓝 (∫ w, (AdaptiveReport.evaluation F w 2)^4 ∂Q.toMeasure)) := by
  intro F
  obtain ⟨Q,_,both⟩ := commonRawGaussianReportLaw_with_moments M hκ (hb.1.trans hb.2.le) F
  refine ⟨Q,both _ (.inr rfl),?_⟩
  simpa using ((both _ (.inl rfl)).moments.mixed 4 (fun _ => 2)).2.2

-- Clearance and relative survival have scaled covariance limit −V(b).
example (hb : b ∈ Ico 0 H) :
    let A := rawRule M κ
    Tendsto (fun n => population n *
      covariance (fun ω => A.hitTime H b n ω) (fun ω => A.survival H b n ω / r b)
        (runLaw M.toSamplerData n)) atTop (𝓝 (-rawGaussianVariance M κ b)) := by
  have h := raw_clockCovariance M hκ hb 2 3
  rw [show rawClockSigns 2 = -1 by rfl, show rawClockSigns 3 = 1 by rfl, mul_neg_one, mul_one] at h
  exact h

example (hb : b ∈ Ico 0 H) :
    Tendsto (rawClockVariance M .empirical κ 4 H b) atTop (𝓝 (rawGaussianVariance M κ b)) :=
  rawClockVariance_population M .empirical hκ 4 hb

example (cap : ℝ → ℝ) (hc : ∀ b, 0 ≤ b → b < cap b) (i : Fin 5) :
    Tendsto (fun k => limsup (rawClockRatio M .empirical cap κ i k) atTop) atTop (𝓝 1) :=
  (rawClockRatio_ideal M .empirical cap hc hκ i).2
end

#print axioms ParticleReview.raw_moments
#print axioms ParticleReview.RawBand.physical_gap
#print axioms ParticleReview.commonRawGaussianRecordPathLaw_with_moments
#print axioms ParticleReview.commonRawGaussianPhysicalPathLaw_with_moments
#print axioms ParticleReview.commonRawGaussianReportLaw_with_moments
#print axioms ParticleReview.commonRawClockVector
#print axioms ParticleReview.raw_clockMatrix
#print axioms ParticleReview.rawClockVariance_growth
#print axioms ParticleReview.rawClockRatio_eventually
#print axioms ParticleReview.rawClockRatio_ideal
#print axioms ParticleReview.rawClockVariance_large

section
open scoped Topology
variable (M : Model d) (hT : M.T = 1)

example (i : Fin M.T) (x : Point d) :
    ((mirrorSchedule M).kernel i x).map M.mass = Measure.dirac (mirrorRank (M.mass x)) :=
  mirrorSchedule_map M i x

include hT

example : ∃ A : RefreshSchedule M, A.Reversible ∧
    (∀ i x, (A.kernel i x).map M.mass = Measure.dirac (mirrorRank (M.mass x))) ∧
    ∀ t ∈ Ioc (0:ℝ) (Real.log 2),
      let f := cutTest M (r t) (fun _ => 1)
      let V := refreshXiCov M A.moves t f t f
      0 < V ∧ V = mirrorD t + (∫ u in 0..t, mirrorD u) ∧ V < t :=
  reflection_below_poisson M hT

example (hb : 0 < b) (hB : b ≤ Real.log 2) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ hε : ε ∈ Ioo (0:ℝ) 1,
      let A := redrawMix (mirrorSchedule M) hε
      A.Reversible ∧ (∀ s ∈ Icc 0 b, ∀ R ∈ A.moves, ScaleMinorizes M s R (ε * r b)) ∧
      0 < cutVariance A b ∧ cutVariance A b < b :=
  mirrorMix_below M hT hb hB

example : cutVariance (mirrorSchedule M) (Real.log 2) = 151/120 - Real.log 2 :=
  mirror_log_two M hT

example (n : ℕ) : ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ b ≤ Real.log 2,
    (mirrorSchedule M).currentMass n ω (mirrorHit M b n ω) < r b ∧
    ∀ j < mirrorHit M b n ω, r b ≤ (mirrorSchedule M).currentMass n ω j :=
  mirrorHit_strict M hT n

example (hb : 0 < b) (hB : b ≤ Real.log 2) :
    Tendsto (fun n => population n * variance (mirrorHitTime M b n) (runLaw M.toSamplerData n))
      atTop (𝓝 (mirrorTotal b - b)) ∧ mirrorTotal b - b < b :=
  ⟨mirrorHitTime_variance M hT hb hB, (mirrorVariance_bounds hb hB).2⟩

example : HasDerivWithinAt (mirrorPairLimit M) (mirrorDensity (Real.log 2))
    (Icc 0 (Real.log 2)) (Real.log 2) := (mirrorPairLimit_slopes M hT).1

example : HasDerivWithinAt (mirrorPairLimit M) (mirrorDensity (Real.log 2) + 31/12)
    (Ici (Real.log 2)) (Real.log 2) := (mirrorPairLimit_slopes M hT).2

example (hb : 0 ≤ b) (hB : b ≤ Real.log 2) :
    let E n := supError b (fun ω l =>
      splitPairs (mirrorSchedule M) n ω l b (fun _ => 1) (fun _ => 1) - mirrorTotal (b-l))
    Tendsto (fun n => ∫ ω, (E n ω)^2 ∂runLaw M.toSamplerData n) atTop (𝓝 0) :=
  (mirrorSplit_uniform M hT hb hB).2

example {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (m : ℕ) :
    (runLaw M.toSamplerData 0).real {ω | 2*m < redrawHit M a ω} ≤ (1-a^2)^m :=
  redrawHit_tail M hT ha m

example {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    (∫ ω, (1/2:ℝ)^redrawHit M a ω ∂runLaw M.toSamplerData 0) - a = redrawBias a ∧
      0 < redrawBias a := redrawHit_bias M hT ha

example : M.evidence < ∫ ω, ∑' j : ℕ, (1/2:ℝ)^(j+1) *
    M.likelihood ((RefreshSchedule.priorRedraw M).deleted 0 ω (j+1)) ∂runLaw M.toSamplerData 0 :=
  redrawEvidence_bias M hT
end

#print axioms ParticleReview.reflection_below_poisson
#print axioms ParticleReview.mirrorCapped_variance
#print axioms ParticleReview.mirrorSurvival_variance
#print axioms ParticleReview.mirrorMix_below
#print axioms ParticleReview.mirrorSplit_uniform
#print axioms ParticleReview.mirrorPairLimit_slopes
#print axioms ParticleReview.redrawHit_bias
#print axioms ParticleReview.redrawEvidence_excess
#print axioms ParticleReview.redrawEvidence_bias

-- Goal 6. The cap H stays fixed as the external level ranges through [0,B].
section
variable {B : ℝ} {a : ℕ} (hrev : S.Reversible)

example (f : Point d → ℝ) (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hB : 0 ≤ B) (hH : B < H) :
    let F : Fin 4 → LevelTest d := fun i => ⟨f,hf,bf,i⟩
    ∃ Q : ProbabilityMeasure (LimitPaths B (Fin 4)),
      ScheduledPathCLT M B (levelValue S F H) (levelCov S F) Q :=
  levelPathCLT S _ hrev hB hH

-- At b = 0 the initial cloud already clears, even if the cap has no events.
example (n : ℕ) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) :
    hitValue S H 0 f 0 n ω = 0 ∧ hitValue S H 0 f 1 n ω = 1 ∧
    hitValue S H 0 f 2 n ω = S.liveMean n ω 0 f ∧
    hitValue S H 0 f 3 n ω = S.liveMean n ω 0 f := by
  simp [hitValue, hit_zero]

example (F : Fin 4 → LevelTest d) (hH : 0 < H) :
    ∃ Q : ProbabilityMeasure (LimitPaths 0 (Fin 4)),
      ProjectedPathMoments 0 (runLaw M.toSamplerData) (levelValue S F H) Q (levelCov S F) := by
  obtain ⟨Q,hQ⟩ := levelPathCLT S F hrev le_rfl hH
  exact ⟨Q,hQ.rawMoments⟩

example (F : Fin a → LevelTest d) (hB : 0 ≤ B) (hH : B < H) :
    let X := fun n ω t i => hitValue S H t (F i).mark (F i).kind n ω
    let D := fun t i => hitCentre M t (F i).mark (F i).kind
    PathScaleLimits M B D (levelCov S F) X ∧
    PathScaleLimits M B D (levelCov S F) (fun n ω => polygon B (n+2) (X n ω)) :=
  level_bias_covariance S F hrev hB hH

example (F : Fin a → RecordCutTest d) (hH : 0 ≤ H) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      ScheduledPathCLT M H (scheduledRecordCut S F) (scheduledRecordCov S F) Q :=
  scheduledRecordCutPathCLT S F hrev hH

example (F : Fin a → PathTest d) (hB : 0 ≤ B) (hH : B < H) :
    ∃ Q : ProbabilityMeasure (LimitPaths B (Fin a)),
      ScheduledPathCLT M B (jointPathValue S F H) (jointPathCov S F) Q :=
  jointPathCLT S F hrev hB hH

example (F : Fin 0 → PathTest d) (hH : 0 < H) :
    ∃ Q : ProbabilityMeasure (LimitPaths 0 (Fin 0)),
      ScheduledPathCLT M 0 (jointPathValue S F H) (jointPathCov S F) Q :=
  jointPathCLT S F hrev le_rfl hH

example (F : Fin a → PathTest d) (hB : 0 ≤ B) (hH : B < H) :
    PathScaleLimits M B (fun t i => (F i).centre M t) (jointPathCov S F)
      (fun n ω => polygon B (n+2) (fun t i => (F i).observation S H n ω t)) :=
  (jointPath_bias_covariance S F hrev hB hH).2

-- The total uses the whole closed interval. Repeating the unit mark is allowed.
example (hH : 0 ≤ H) :
    let F : Fin 2 → Point d → ℝ := fun _ _ => 1
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin 2)),
      ScheduledPathCLT M H (totalValue S F) (totalPathCov S F) Q :=
  totalPathCLT S _ hrev hH (fun _ => measurable_const) (fun _ => ⟨1,by simp⟩)

example (F : Fin a → Point d → ℝ) (hH : 0 ≤ H)
    (hf : ∀ i, Measurable (F i)) (bf : ∀ i, ∃ C : ℝ, ∀ x, |F i x| ≤ C) :
    PathScaleLimits M H (fun _ i => ∫ x, F i x ∂M.prior) (totalPathCov S F)
      (fun n ω t i => totalAt S t (F i) n ω) :=
  (total_bias_covariance S F hrev hH hf bf).1

example (s t : ClockInterval H) :
    totalPathCov S (fun (_ : Fin 2) _ => 1) s 0 t 1 = 0 := by
  let q (u : ClockInterval H) := Report.total u (fun (_ : Point d) => 1)
    measurable_const ⟨1, by simp⟩
  apply tendsto_nhds_unique (statistic_covariance S hrev (q s) (q t))
  have hu (n : ℕ) (u : ClockInterval H) : statistic S (q u) n = fun _ => 1 :=
    funext (fun ω => totalAt_one S u n ω)
  simp only [hu]
  simp [covariance]

example {m l : ℕ} (F : RefreshTests M S.moves m l) (hH : 0 ≤ H) :
    S.CompanionEstimates F H :=
  scheduledCompanions S hrev F hH

example {m l : ℕ} (F : RefreshTests M S.moves m l) :
    S.StoppedEvidenceCLT F H :=
  scheduledStoppedEvidenceCLT S hrev F H

example (n : ℕ) (hb : 0 < b) :
    0 < (runLaw M.toSamplerData n).real {ω | ¬ ∃ j, (pureCopy M).currentMass n ω j < r b} :=
  (pureCopy_miss_lower M n hb).1.trans_le (pureCopy_miss_lower M n hb).2

example (n : ℕ) (hb : 0 ≤ b) :
    (runLaw M.toSamplerData n).real {ω | ¬ ∃ j, (pureCopy M).currentMass n ω j < r b} =
      (1-r b)^(n+2) :=
  pureCopy_miss_exact M n hb

-- The bounded law excludes the time row, .threshold 0.
example (hH : 0 ≤ H) (F : Fin a → Report d H)
    (hb : ∀ i, (F i).kind ≠ .threshold 0) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => uncappedValue S (F i) n ω))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (reportCov S F)) :=
  (uncappedJointCLT S hrev hH F hb).2.1

example (hH : 0 ≤ H) (F : Fin a → Report d H)
    (hf : ∀ i, (F i).kind = .threshold 0 → ∀ n, ∀ᵐ ω ∂runLaw M.toSamplerData n,
      ∃ j, S.currentMass n ω j < r (F i).time) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => uncappedValue S (F i) n ω))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (reportCov S F)) :=
  (uncappedWeak S hrev hH F hf).2

-- A finite time needs additional tail control for its moments.
-- The one-attempt reflection schedule supplies this through log 2.
example (hT : M.T = 1) (hH : 0 ≤ H) (F : Fin a → Report d H)
    (ht : ∀ i, (F i).kind = .threshold 0 → ((F i).time : ℝ) ≤ Real.log 2)
    (k : ℕ) (j : Fin k → Fin a) :
    let R := mirrorSchedule M
    let G := multivariateGaussian 0 (reportCov R F)
    Tendsto (fun n => ∫ ω, ∏ u, uncappedValue R (F (j u)) n ω ∂runLaw M.toSamplerData n)
      atTop (nhds (∫ z, ∏ u, z (j u) ∂G)) :=
  ((mirrorUncappedJointCLT M hT hH F ht).2.2.1 k j).2.2

example (hH : 0 ≤ H) (F : Fin a → StoppedReport M H) :
    ReportScale M (fun n ω i => (F i).observed S n ω)
      (fun i => target M (F i).comparison) (reportCov S (fun i => (F i).comparison)) :=
  (jointStoppedCLT S hrev hH F).2.2.2

variable {E : Type*} [MeasurableSpace E] (P : RankPresentation S E)

example (hH : 0 ≤ H) (F : Fin a → TargetReport E H) (hF : ∀ i, (F i).Supported P) :
    TendstoInDistribution (fun n ζ => WithLp.toLp 2 (fun i => targetValue P (F i) n ζ))
      atTop id P.targetLaw (multivariateGaussian 0 (targetReportCov P (targetAttemptKernel P) F)) :=
  (nativeJointCLT P hrev (realizes_targetAttemptKernel P) hH F hF).2.1

example (hH : 0 ≤ H) (F : Fin a → TargetReport E H) (hF : ∀ i, (F i).Supported P)
    (hb : ∀ i, (F i).kind ≠ .threshold 0) :
    TendstoInDistribution (fun n ζ => WithLp.toLp 2 (fun i => targetUncappedValue P (F i) n ζ))
      atTop id P.targetLaw (multivariateGaussian 0 (targetReportCov P (targetAttemptKernel P) F)) :=
  (nativeUncappedJointCLT P hrev (realizes_targetAttemptKernel P) hH F hF hb).2.1

-- A quadratic bound on the actual target search suffices for time covariances.
example (hH : 0 ≤ H) (F : Fin a → TargetReport E H) (hF : ∀ i, (F i).Supported P)
    (hb : ∀ i, (F i).kind = .threshold 0 → ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      ∀ᵐ ζ ∂P.targetLaw n, ∃ j : ℕ, (j : ℝ) ≤ C * population n ^ 2 ∧
        P.targetCurrentMass n ζ j < r (F i).time) (i j : Fin a) :
    Tendsto (fun n => population n * covariance (targetUncappedStatistic P (F i) n)
      (targetUncappedStatistic P (F j) n) (P.targetLaw n)) atTop
      (nhds (targetReportCov P (targetAttemptKernel P) F i j)) := by
  obtain ⟨hf,ht⟩ := targetTimeConditions_of_quadratic P F hb
  exact (nativeUncappedTimeJointCLT P hrev (realizes_targetAttemptKernel P) hH F hF hf ht).2.2.2.2.2 i j

example (hH : 0 ≤ H) (F : Fin a → TargetStoppedReport P H) :
    TendstoInDistribution (fun n ζ => WithLp.toLp 2 (fun i => (F i).scaled n ζ))
      atTop id P.targetLaw (multivariateGaussian 0 (targetStoppedCov (targetAttemptKernel P) F)) :=
  (nativeJointStoppedCLT hrev (realizes_targetAttemptKernel P) hH F).2.1

example {δ : ℝ} (hδ : 0 < δ) :
    let g := TargetPayoff.likelihood P
    ∃ t : ℝ, 0 < t ∧ g.gapCentre δ t = 0 ∧
      Tendsto (fun n => population n * variance (g.observed δ P.likelihood n) (P.targetLaw n))
        atTop (nhds (targetTotalCov P (targetAttemptKernel P) t P.likelihood t P.likelihood)) := by
  obtain ⟨t,ht,heq,_,_,_,_,_,_,hv⟩ :=
    targetStoppedEvidenceCLT P hrev (realizes_targetAttemptKernel P) hδ
  exact ⟨t,ht,heq,hv⟩
end

#print axioms ParticleReview.levelPathCLT
#print axioms ParticleReview.level_bias_covariance
#print axioms ParticleReview.totalPathCLT
#print axioms ParticleReview.total_bias_covariance
#print axioms ParticleReview.scheduledRecordCutPathCLT
#print axioms ParticleReview.pureCopy_miss_exact
#print axioms ParticleReview.uncappedTimeJointCLT
#print axioms ParticleReview.nativeUncappedTimeJointCLT
#print axioms ParticleReview.mirrorUncappedJointCLT
#print axioms ParticleReview.uncappedJointCLT
#print axioms ParticleReview.jointStoppedCLT
#print axioms ParticleReview.nativeJointCLT
#print axioms ParticleReview.scheduledStoppedEvidenceCLT
#print axioms ParticleReview.jointPathCLT
#print axioms ParticleReview.jointPath_bias_covariance
#print axioms ParticleReview.scheduledCompanions
#print axioms ParticleReview.nativeUncappedJointCLT
#print axioms ParticleReview.uncappedWeak
#print axioms ParticleReview.nativeJointStoppedCLT
#print axioms ParticleReview.targetStoppedEvidenceCLT

section AboveBand
open ParticleReview.Shrinking
open scoped Topology
variable (M : Model d) {δ t : ℕ → ℝ} {x : Point d}
  (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hx hδ hd hbig ht

example (D : ℝ) :
    TimeMoments (runLaw M.toSamplerData) (fun n ω => bandLayer M δ t n ω D)
      (gaussianReal 0 (rareCoefficient M x).toNNReal) (fun z => max 0 (z - D)) :=
  gaussian_band_layer_moments M hx hδ hd hbig ht D

example :
    Tendsto (fun n => ∫ ω, bandLayer M δ t n ω 0 ^ 2 ∂runLaw M.toSamplerData n)
      atTop (𝓝 (rareCoefficient M x / 2)) :=
  gaussian_band_layer_zero_second M hx hδ hd hbig ht

example (D E : ℝ) :
    Tendsto (fun n => covariance (fun ω => bandLayer M δ t n ω D)
      (fun ω => bandLayer M δ t n ω E) (runLaw M.toSamplerData n)) atTop
        (𝓝 (covariance (fun z => max 0 (z - D)) (fun z => max 0 (z - E))
          (gaussianReal 0 (rareCoefficient M x).toNNReal))) :=
  gaussian_band_layer_covariance M hx hδ hd hbig ht D E

example {D : ℕ → ℝ}
    (ha : Tendsto (fun n => (r (t n) + D n * bandWidth n (t n)) / r (t n)) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ ω, (bandLayer M δ t n ω (D n) -
      max 0 (bandMax M δ t n ω - D n))^2 ∂runLaw M.toSamplerData n) atTop (𝓝 0) :=
  gaussian_band_layer_agreement_L2 M hx hδ hd hbig ht ha

example (D : ℝ) :
    Tendsto (fun n => ∫ ω, (bandLayer M δ t n ω (bandMax M δ t n ω + D) -
      max 0 (-D)) ^ 2 ∂runLaw M.toSamplerData n) atTop (𝓝 0) :=
  gaussian_band_edge_moments M hx hδ hd hbig ht D

example :
    Tendsto (fun n => ∫ ω, (Real.sqrt (population n * r (t n)) *
      (1 - liveMean M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n))
        (rankMark M (currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)))))) ^ 2
        ∂runLaw M.toSamplerData n) atTop (𝓝 0) :=
  gaussian_band_ties_second M hx hδ hd hbig ht

example {ε : ℝ} (D : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ B : Set (Point d), MeasurableSet B →
      (∀ y ∈ B, M.mass y < 2*r (t n)) →
      |(runLaw M.toSamplerData n).real ({ω | bandMax M δ t n ω < D} ∩ {ω | ω ∈
        occupancyMissed M B n (stopIndex M.toSamplerData n ω (δ n))}) -
        Real.exp (-(fineRate M x * bandBudget M δ n B)) *
          (gaussianReal 0 (rareCoefficient M x).toNNReal).real (Iio D)| < ε :=
  gaussian_band_avoid_joint M hx hδ hd hbig ht D he

example {A : ℕ → Set (Point d)} (hA : ∀ n, MeasurableSet (A n)) :
    ModePresent M δ A ↔ ∀ D : ℝ,
      ModeLarge M δ (bandSet M A (fun n => r (t n) + D * bandWidth n (t n))) :=
  gaussian_band_presence M hx hδ hd hbig ht hA

example {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ A : Set (Point d), MeasurableSet A →
      |bandAbsent M δ n A - ∫ D : ℝ, Real.exp (-(fineRate M x *
        bandBudget M δ n (A ∩ {y | M.mass y < r (t n) + D * bandWidth n (t n)})))
        ∂gaussianReal 0 (rareCoefficient M x).toNNReal| < ε :=
  gaussian_band_absence M hx hδ hd hbig ht he

example {m : ℕ} (u w : Fin m → ℝ) (b : ℝ)
    (hu : ∀ i, u i ∈ Ioc (0:ℝ) 1) :
    let V := rareCoefficient M x * (∑ i, ∑ j, w i * w j * min (u i) (u j)) +
      b^2 * lateVariance M
    0 ≤ V ∧ TendstoInDistribution (fun n ω =>
      (∑ i, w i * bandDeficit M δ t n ω (u i * r (t n))) +
      b * Real.sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) :=
  gaussian_band_projected_cuts M hx hδ hd hbig ht u w b hu

example (a c b : ℝ) :
    let V := rareCoefficient M x * (a^2 / 2 + a*c + c^2) + b^2 * lateVariance M
    0 ≤ V ∧ TendstoInDistribution (fun n ω =>
      a * bandDeficit M δ t n ω (r (t n) / 2) + c * bandDeficit M δ t n ω (r (t n)) +
      b * Real.sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) :=
  gaussian_band_half_joint M hx hδ hd hbig ht a c b

-- The increment between the two cuts has variance C/2.
example :
    TendstoInDistribution (fun n ω =>
      bandDeficit M δ t n ω (r (t n)) - bandDeficit M δ t n ω (r (t n) / 2))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 (rareCoefficient M x / 2).toNNReal) := by
  have h := (gaussian_band_half_joint M hx hδ hd hbig ht (-1) 1 0).2
  norm_num at h
  simpa only [sub_eq_neg_add, mul_one_div] using h

-- Repeating a level with opposite weights gives a degenerate limit.
example :
    TendstoInDistribution (fun _ _ => (0 : ℝ)) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 0) := by
  have h := (gaussian_band_projected_cuts M hx hδ hd hbig ht ![1,1] ![1,-1] 0
    (by intro i; fin_cases i <;> norm_num [Set.mem_Ioc])).2
  norm_num [Fin.sum_univ_two] at h ⊢
  exact h

omit hx in
example (hdim : (d:ℝ) < 4*M.b) :
    let V := lateVariance M / M.evidence ^ 2
    let X := fun n ω => Real.sqrt (population n) * (t n - firstHitTime M (δ n) n ω)
    TendstoInDistribution X atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) ∧
      TimeMoments (runLaw M.toSamplerData) X (gaussianReal 0 V.toNNReal) id :=
  ⟨shrinking_time_raw M hdim hδ hd ht,
    above_time_gaussian_moments_model M hδ hd one_pos (hbig.eventually_ge_atTop 1) ht hdim⟩

omit hx hbig in
example {p ρ : ℝ} (hr : 0 < ρ) (hlow : ∀ᶠ n in atTop, ρ ≤ population n * δ n)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hpeak : p ≤ peakExponent M)
    {A : Type*} [MeasurableSpace A] {Q : Measure A} [IsProbabilityMeasure Q] {Y : A → ℝ}
    (hw : TendstoInDistribution (fun n ω => Real.sqrt (population n) * r (t n)^(1/2-p) *
      (t n - firstHitTime M (δ n) n ω)) atTop Y (runLaw M.toSamplerData) Q) :
    TimeMoments (runLaw M.toSamplerData) (fun n ω => Real.sqrt (population n) * r (t n)^(1/2-p) *
      (t n - firstHitTime M (δ n) n ω)) Q Y :=
  above_time_band_transfer_model M hδ hd hr hlow ht hp hp' hpeak hw

example (hdim : (d:ℝ) = 4*M.b) :
    let V := lateVariance M / M.evidence ^ 2 +
      (meshPeakCoefficient M x) ^ 2 * rareCoefficient M x / 6
    let X := fun n ω => Real.sqrt (population n) * (t n - firstHitTime M (δ n) n ω)
    TendstoInDistribution X atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) ∧
      TimeMoments (runLaw M.toSamplerData) X (gaussianReal 0 V.toNNReal) id :=
  above_time_critical_model M hx hδ hd hbig ht hdim

example (hdim : 4*M.b < (d:ℝ)) :
    let p := peakExponent M
    let V := (meshPeakCoefficient M x)^2 * rareCoefficient M x *
      (2*p^2 / ((1+p)*(1+2*p)))
    let X := fun n ω => Real.sqrt (population n) * (r (t n))^((1:ℝ)/2-p) *
      (t n - firstHitTime M (δ n) n ω)
    TendstoInDistribution X atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) ∧
      TimeMoments (runLaw M.toSamplerData) X (gaussianReal 0 V.toNNReal) id :=
  above_time_higher_model M hx hδ hd hbig ht hdim

-- Alternate a fixed-budget strip with the empty target.
example (D τ : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop,
      let A := if Even n then bandStrip M δ t (fun _ => D) τ n else ∅
      |bandAbsent M δ n A - ∫ z : ℝ, Real.exp (-(fineRate M x *
        bandBudget M δ n (A ∩ {y | M.mass y < r (t n) + z * bandWidth n (t n)})))
        ∂gaussianReal 0 (rareCoefficient M x).toNNReal| < ε := by
  filter_upwards [gaussian_band_absence M hx hδ hd hbig ht he] with n hn
  apply hn
  split
  · exact measurable_bandStrip M δ t _ τ n
  · exact MeasurableSet.empty

-- The lower edge alone determines the limit if the strip contains every
-- fixed positive budget eventually. No upper bound on its width is needed.
example (D : ℝ) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop) :
    Tendsto (fun n => bandAbsent M δ n (bandStrip M δ t (fun _ => D) (τ n) n))
      atTop (𝓝 ((gaussianReal 0 (rareCoefficient M x).toNNReal).real (Iio D))) := by
  let F := (gaussianReal 0 (rareCoefficient M x).toNNReal).real (Iio D)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [(gaussian_band_cdf M hx hδ hd hbig ht D).eventually (lt_mem_nhds ha)]
      with n hn
    refine lt_of_lt_of_le hn (measureReal_mono ?_)
    intro ω hω i hi
    exact (not_lt_of_ge hi.1) ((mass_live_le_currentMass M n ω _ i).trans_lt
      ((bandMax_lt_iff M δ t n ω D).mp hω))
  · have he : Tendsto (fun u => F + Real.exp (-(fineRate M x * u)) * (1 - F))
        atTop (𝓝 F) := by
      simpa using (((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (fineRate_pos M x))).mul_const (1 - F)).const_add F)
    obtain ⟨u,hu,hb'⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (he.eventually (gt_mem_nhds hb))).exists
    filter_upwards [hτ.eventually_ge_atTop u, (occupancy_log hδ hd).eventually_ge_atTop 0,
      (gaussian_band_strip M hx hδ hd hbig ht D hu).eventually (gt_mem_nhds hb')] with n hun hl hn
    refine lt_of_le_of_lt (measureReal_mono ?_) hn
    intro ω hω i hi
    exact hω i ⟨hi.1, hi.2.trans_le (add_le_add_right (div_le_div_of_nonneg_right hun
      (mul_nonneg (by unfold population; positivity) hl)) _)⟩

end AboveBand

section PilotAndClearance
open ParticleReview.Shrinking
open scoped Topology
variable (M : Model d) {δ t : ℕ → ℝ} {ρ : ℝ}

example (hδ : ∀ n, 0 < δ n) (n : ℕ) (ω : Noise M.toSamplerData n) :
    stopIndex M.toSamplerData n ω (timePilotTolerance δ n) ≤
      stopIndex M.toSamplerData n ω (δ n) :=
  timePilot_stop_le M hδ n ω

example (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hdim : (d:ℝ) = 4*M.b) :
    TendstoInDistribution (fun n ω =>
      let k := stopIndex M.toSamplerData n ω (δ n)
      let D := t n - firstHitTime M (δ n) n ω + Real.log (stopMean M δ n ω) +
        timePilotCorrection M δ n ω
      normalizedRemainder M δ n ω * D / g3EvidenceSE M n k ω)
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) :=
  mesh_time_corrected_pivot M hδ hr hρ ht hdim

example {k : ℕ} (hk : 0 < k) (n : ℕ) {b q : ℝ} (hb : 0 < b) (hq : 0 < q) :
    ¬ Integrable (fun ω => ((Moderate.firstStrictCount (trapFamily hk) b n ω : ℝ) /
      (population n) ^ 2) ^ q) (runLaw (trapFamily hk).toSamplerData n) :=
  trapFamily_clearance hk n hb hq

-- The nonnegative integral is infinite on this fixed row.
example {k : ℕ} (hk : 0 < k) (n : ℕ) {b q : ℝ} (hb : 0 < b) (hq : 0 < q) :
    (∫⁻ ω, ENNReal.ofReal (((Moderate.firstStrictCount (trapFamily hk) b n ω : ℝ) /
      (population n) ^ 2) ^ q) ∂runLaw (trapFamily hk).toSamplerData n) = ⊤ :=
  trapFamily_clearance_moment hk n hb hq

end PilotAndClearance

section UncorrectedTime
open ParticleReview.Shrinking
open scoped Topology BoundedContinuousFunction
variable (M : Model d) {p u : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)

example : Continuous (fun y : Ioi (0:ℝ) => meshRankLaw M y.property hp) :=
  meshRankLaw_continuous M hp

example (f : ℝ →ᵇ ℝ) (K : Set (Ioi (0:ℝ))) (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n y => ∫ ω, f (timeRankSample M p n y ω) ∂runLaw M.toSamplerData n)
      (fun y => ∫ a, f a ∂(meshRankLaw M y.property hp : Measure ℝ)) atTop K :=
  meshRankLaw_uniform M hp f K hK

include hp1 in
example : Continuous (timeRankTable M hp) :=
  timeRankTable_continuous M hp hp1

include hp1 in
example (K : Set (Ioi (0:ℝ))) (hK : IsCompact K) :
    TendstoUniformlyOn (timeRankRowTable M p) (timeRankTable M hp) atTop K :=
  timeRankTable_uniform M hp hp1 K hK

include hp1 in
example (hu : 0 < u) : NullSingletonClass (meshRankLaw M hu hp : Measure ℝ) :=
  meshRankLaw_atomless M hu hp hp1

variable {δ t : ℕ → ℝ} {x : Point d} {ρ : ℝ} (hx : M.V x = 0)
  (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
  (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
  (hdim : 4*M.b ≤ (d:ℝ))

include hdim in
example : NullSingletonClass (meshEndpointLaw M x hr : Measure ℝ) :=
  meshEndpointLaw_atomless M x hr hdim

include hx hδ hr hρ in
example : Tendsto (fun z => timeFitEstimate M δ z.1 z.2) (probabilityRows M)
    (𝓝 (timeFitParameter M x ρ)) :=
  timeFitEstimate_limit M hx hδ hr hρ

include hx hδ hr hρ hdim in
example : Tendsto (fun z => meshFitBias M δ z.1 z.2) (probabilityRows M)
    (𝓝 (∫ y, y ∂(meshEndpointLaw M x hr : Measure ℝ))) :=
  meshFitBias_limit M hx hδ hr hρ hdim

include hx hδ hr hρ hdim in
example : Tendsto (fun z => meshFitVariance M δ z.1 z.2) (probabilityRows M)
    (𝓝 (variance id (meshEndpointLaw M x hr : Measure ℝ))) :=
  meshFitVariance_limit M hx hδ hr hρ hdim

include hx hδ hr hρ ht hdim in
example (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      let P := runLaw M.toSamplerData n
      let X := firstHitTime M (δ n) n
      let a := (population n)^peakExponent M
      ε ≤ max |meshFitBias M δ n ω - a * (t n - ∫ y, X y ∂P)|
        |(meshFitVariance M δ n ω / a^2) / variance X P - 1|}) atTop (𝓝 0) :=
  mesh_time_fit_actual M hx hδ hr hρ ht hdim ε he

include hx hδ hr hρ ht hdim in
example :
    let Q := (meshEndpointLaw M x hr : Measure ℝ)
    TendstoInDistribution (fun n ω =>
      ((population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω) -
        meshFitBias M δ n ω) / Real.sqrt (meshFitVariance M δ n ω))
      atTop (fun y => (y - ∫ a, a ∂Q) / Real.sqrt (variance id Q))
      (runLaw M.toSamplerData) Q :=
  mesh_time_standardized M hx hδ hr hρ ht hdim

include hx hδ hr hρ ht hdim in
example :
    TendstoInDistribution (fun n ω =>
      (meshFitLaw M (timeFitEstimate M δ n ω) : Measure ℝ).real
        (Ioi ((population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))))
      atTop id (runLaw M.toSamplerData) unitDraw :=
  mesh_time_upper M hx hδ hr hρ ht hdim

variable {lo hi : ℝ} (hl : 0 < lo)
  (hb : ∀ᶠ n in atTop, population n * δ n ∈ Icc lo hi)

include hδ ht hl hb in
example (hc : (d:ℝ) = 4*M.b) :
    TendstoInDistribution (meshTimeUpper M δ t) atTop id (runLaw M.toSamplerData) unitDraw :=
  mesh_time_upper_compact M hδ ht hc.ge hl hb

include hδ ht hl hb in
example (hg : 4*M.b < (d:ℝ)) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ meshTimeFitError M δ t n ω})
      atTop (𝓝 0) :=
  mesh_time_fit_compact M hδ ht hg.le hl hb ε he

include hδ ht hdim hl hb in
example :
    Tendsto (fun n => (runLaw M.toSamplerData n).real
      {ω | meshTimeUpper M δ t n ω ∈ Icc (1/40) (39/40)}) atTop (𝓝 (19/20)) := by
  have h := mesh_time_coverage_compact M hδ ht hdim hl hb (α := 1/40) (β := 39/40)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

include hdim in
example (δ : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    ∃ l r : ℝ, l ≤ r ∧
      {s : ℝ | meshTimeUpper M δ (fun _ => s) n ω ∈ Icc (1/40) (39/40)} = Icc l r :=
  mesh_time_interval M hdim δ n ω (by norm_num) (by norm_num) (by norm_num)

include hdim hδ ht hl hb in
example :
    ∃ l r : ∀ n, Noise M.toSamplerData n → ℝ,
      (∀ n, Measurable (l n) ∧ Measurable (r n) ∧ ∀ ω, l n ω ≤ r n ω) ∧
      Tendsto (fun n => (runLaw M.toSamplerData n).real
        {ω | t n ∈ Icc (l n ω) (r n ω)}) atTop (𝓝 (19/20)) := by
  choose l r h using fun n => mesh_time_measurable_interval M hdim δ n
    (α := 1/40) (β := 39/40) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨l,r,fun n => ⟨(h n).1,(h n).2.1,fun ω => ((h n).2.2 ω).1⟩,?_⟩
  have hc := mesh_time_coverage_compact M hδ ht hdim hl hb (α := 1/40) (β := 39/40)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (39:ℝ)/40 - 1/40 = 19/20 by norm_num] at hc
  refine hc.congr (fun n => congrArg (runLaw M.toSamplerData n).real ?_)
  exact Set.ext fun ω => Set.ext_iff.mp ((h n).2.2 ω).2 (t n)

end UncorrectedTime

section TimeAtAllRates
open ParticleReview.Shrinking ParticleReview.Shrinking.TimeClosure
open scoped Topology
variable (M : Model d) {δ t : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
  (hd : Tendsto δ atTop (𝓝 0))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
  (hdim : 4*M.b ≤ (d:ℝ))

include hδ hd ht in
example (hc : (d:ℝ) = 4*M.b) :
    TendstoInDistribution (TimeClosure.upper M δ t) atTop id (runLaw M.toSamplerData) unitDraw :=
  mesh_time_upper_all M hδ hd ht hc.ge

include hδ hd ht in
example (hg : 4*M.b < (d:ℝ)) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n (miss M δ t ε n)) atTop (𝓝 0) :=
  mesh_time_moving_all M hδ hd ht hg.le ε he

include hδ hd ht hdim in
example {a : ℝ} (ha : 0 < a) (h : ∀ᶠ n in atTop, a ≤ population n * δ n)
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ aboveError M δ t n ω}) atTop (𝓝 0) :=
  mesh_time_fit_above M hδ hd ht hdim ha h ε he

-- One-sided 95% coverage, with each boundary used separately.
include hδ hd ht hdim in
example : Tendsto (fun n => (runLaw M.toSamplerData n).real
    {ω | TimeClosure.upper M δ t n ω ∈ Icc 0 (19/20)}) atTop (𝓝 (19/20)) ∧
    Tendsto (fun n => (runLaw M.toSamplerData n).real
    {ω | TimeClosure.upper M δ t n ω ∈ Icc (1/20) 1}) atTop (𝓝 (19/20)) := by
  constructor
  · simpa only [sub_zero] using mesh_time_coverage_all M hδ hd ht hdim (α := 0) (β := 19/20)
      le_rfl (by norm_num) (by norm_num)
  · simpa only [show (1:ℝ) - 1/20 = 19/20 by norm_num] using
      mesh_time_coverage_all M hδ hd ht hdim (α := 1/20) (β := 1)
        (by norm_num) (by norm_num) le_rfl

include hδ hd ht hdim in
example : ∃ l r : ∀ n, Noise M.toSamplerData n → ℝ,
    (∀ n, Measurable (l n) ∧ Measurable (r n) ∧ ∀ ω, l n ω ≤ r n ω ∧
      {s : ℝ | TimeClosure.upper M δ (fun _ => s) n ω ∈ Icc (1/40) (39/40)} =
        Icc (l n ω) (r n ω)) ∧
    Tendsto (fun n => (runLaw M.toSamplerData n).real
      {ω | t n ∈ Icc (l n ω) (r n ω)}) atTop (𝓝 (19/20)) :=
  interval_95 M ⟨hδ,hd,ht,hdim⟩

include hδ hd ht hdim in
example : ∃ l r : ∀ n, Noise M.toSamplerData n → ℝ,
    (∀ n, Measurable (l n) ∧ Measurable (r n) ∧ ∀ ω, l n ω ≤ r n ω ∧
      {s : ℝ | TimeClosure.upper M δ (fun _ => s) n ω ∈ Icc (1/2) (1/2)} =
        Icc (l n ω) (r n ω)) ∧
    Tendsto (fun n => (runLaw M.toSamplerData n).real
      {ω | t n ∈ Icc (l n ω) (r n ω)}) atTop (𝓝 (0:ℝ)) := by
  simpa only [sub_self] using mesh_time_interval_all M hδ hd ht hdim (α := 1/2) (β := 1/2)
    (by norm_num) le_rfl (by norm_num)

example (n : ℕ) (ω : Noise M.toSamplerData n) (hp : timePilot M δ n ω = 0)
    (hv : timeFitEvidence M δ n ω = 0) :
    parameter M δ n ω = (Real.log (timeFitMass M δ n ω).val,0,0) := by
  simp [parameter,hp,hv]

-- At p = 1/3, the submesh examples exhibit zero, finite positive and infinite J.
example (hp : peakExponent M = 1/3) :
    Tendsto (occupancyTimeRatio M (powerTolerance 1)) atTop (𝓝 0) ∧
    (∀ n, occupancyTimeRatio M (powerTolerance (1/2)) n = 1) ∧
    Tendsto (occupancyTimeRatio M (powerTolerance (1/4))) atTop atTop := by
  refine ⟨powerTolerance_ratio_zero M zero_le_one (by rw [hp]; norm_num),?_,
    powerTolerance_ratio_atTop M (by norm_num) (by rw [hp]; norm_num)⟩
  intro n
  rw [powerTolerance_ratio_eq M (by norm_num : (0:ℝ) ≤ 1/2) n,hp]
  norm_num

-- Three residue classes realize mesh ratios 1/N, 1 and √N on the original rows.
private noncomputable def mixedTolerance (n : ℕ) : ℝ := if n % 3 = 0 then ((population n)^2)⁻¹
  else if n % 3 = 1 then (population n)⁻¹ else (Real.sqrt (population n))⁻¹

include hdim in
example : TendstoInDistribution
    (TimeClosure.upper M mixedTolerance (fun n => crossingAt M (mixedTolerance n))) atTop id
      (runLaw M.toSamplerData) unitDraw := by
  have hp (n) : 0 < mixedTolerance n := by
    have h := regime_population_pos n
    unfold mixedTolerance
    split_ifs <;> positivity
  have h0 : Tendsto mixedTolerance atTop (𝓝 0) := by
    unfold mixedTolerance
    exact (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0) |>.comp
      population_tendsto_atTop)).if' ((tendsto_inv_atTop_zero.comp population_tendsto_atTop).if'
        (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp population_tendsto_atTop)))
  exact all_rates M _ _ (regime_crossingAt M hp h0 hdim)

end TimeAtAllRates

section TimeCube
open ParticleReview.Shrinking ParticleReview.Shrinking.TimeClosure
open scoped Topology
variable (M : Model d) {x : Point d} (hx : M.V x = 0) (hdim : 4*M.b ≤ (d:ℝ))

include hx hdim in
example {j : ℕ} {ν : ProbabilityMeasure (Fin (meshSize j) → Icc (0:ℝ) 1)}
    (hν : MeshGridMoments M x (peakExponent M) (meshWidth j) ν)
    (u : Ioi (0:ℝ)) (y : ℝ) :
    let B := meshCubeGrid (peakExponent M) (meshWidth j) (meshSize j) u.val
    (ν : Measure _).real {z | y < B z} ≤ (rankLaw M u).real (Ioi y) ∧
    (rankLaw M u).real (Ioi y) ≤ (ν : Measure _).real {z | y - meshWidth j ≤ B z} +
      budget M x (peakExponent M) u.val 1 j :=
  cube_bracket M hx (peakExponent_pos M) (timeFit_power_le M hdim) u.property one_pos hν y

include hdim in
example (a b : Ioi (0:ℝ)) (hab : a ≤ b) (y : ℝ) :
    (rankLaw M a).real (Ioi y) ≤ (rankLaw M b).real (Ioi y) :=
  rank_tail_mono M hdim y hab

variable (ν : ∀ j : ℕ, ProbabilityMeasure (Fin (meshSize j) → Icc (0:ℝ) 1))
  (hν : ∀ j, MeshGridMoments M x (peakExponent M) (meshWidth j) (ν j))

include hx hdim hν in
example (K : Set (Ioi (0:ℝ))) (hK : IsCompact K) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ u ∈ K, ∀ v w y : ℝ,
      |(cubeFitLaw M (ν j) u v w : Measure ℝ).real (Ioi y) -
        (meshFitLaw M (Real.log u.val,v,w) : Measure ℝ).real (Ioi y)| < ε :=
  cube_fit_tails M x hx hdim ν hν K hK ε he

include hx hdim hν in
example (K : Set (Ioi (0:ℝ))) (hK : IsCompact K) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ u ∈ K, ∀ y : ℝ,
      let B := meshCubeGrid (peakExponent M) (meshWidth j) (meshSize j) u.val
      (ν j : Measure _).real {z | y - meshWidth j ≤ B z} +
        budget M x (peakExponent M) u.val 1 j - (ν j : Measure _).real {z | y < B z} < ε :=
  cube_bracket_close M hx hdim one_pos ν hν K hK ε he

end TimeCube

section AdaptiveJoint
open scoped Topology
variable {m l : ℕ} (M : Model d) (κ : ℝ) (F : Tests M m l) (H : ℝ)

-- The law is fixed before the algorithm, also on the singleton horizon.
example (hκ : 0 < κ) :
    ∃ ν : ProbabilityMeasure (LimitPaths 0 (Coord m l)), RawGaussianLaw M κ F 0 ν ∧
      RawConclusions (rawRule M κ) κ F 0 ν ∧ RawConclusions (rawOracleRule M κ) κ F 0 ν := by
  obtain ⟨_,_,_,ν,hg,both⟩ := adaptiveGeneralJointCLT M κ F 0 hκ le_rfl
  exact ⟨ν,hg,both _ (.inl rfl),both _ (.inr rfl)⟩

-- The actual live-evidence and two-time evidence covariances on both rows.
example (hκ : 0 < κ) (hH : 0 ≤ H) (i : Fin l) (ε : ℝ) (he : 0 < ε) :
    ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
      ∀ᶠ n in atTop, ∀ s t : ClockInterval H,
        |population n * covEntry (runLaw M.toSamplerData n) (A.observe F n) s (.live i) t .evidence -
          rawJointCov M κ F s (.live i) t .evidence| < ε ∧
        |population n * covEntry (runLaw M.toSamplerData n) (A.observe F n) s .evidence t .evidence -
          rawJointCov M κ F s .evidence t .evidence| < ε := by
  obtain ⟨_,_,_,_,_,both⟩ := adaptiveGeneralJointCLT M κ F H hκ hH
  intro A hA
  filter_upwards [(both A hA).observation.covariance ε he] with n hn s t
  exact ⟨hn s t _ _,hn s t _ _⟩

-- Both masses have the negative sign and both log clocks the positive sign.
example (hκ : 0 < κ) (hH : 0 ≤ H) (A : AdaptiveRule M)
    (hA : A = rawRule M κ ∨ A = rawOracleRule M κ) (h : CutoffKind) :
    VanishesInL2 M H (fun n ω t =>
      A.scaled F n ω t (massCoord h) + r t * A.scaled F n ω t (.cut F.oneIndex)) ∧
    VanishesInL2 M H (fun n ω t =>
      A.scaled F n ω t (clockCoord h) - A.scaled F n ω t (.cut F.oneIndex)) :=
  ⟨(rawCompanions F hκ hH hA).mass h,(rawCompanions F hκ hH hA).clock h⟩

-- At N = 2 and H = 3/4, the second birth has half its usual 1/N weight
-- in the interpolated record. The evidence still uses only event 1.
example (A : AdaptiveRule M) (ω : Noise M.toSamplerData 0) (f : Point d → ℝ) :
    A.recordAt 0 ω (3/4) f = A.recordMean 0 ω 1 f + f (A.birth 0 ω 2) / 4 ∧
    polygon (3/4) 2 (A.scaled F 0 ω) (3/4) .evidence =
      Real.sqrt 2 * (A.totalAtIndex 0 ω 1 - M.evidence) := by
  have he : completed 0 (3/4) = 1 := by norm_num [completed,population]
  constructor
  · simp only [AdaptiveRule.recordAt,he,population]
    norm_num
    ring
  · simp [polygon,AdaptiveRule.scaled,AdaptiveRule.observe,centre,he,population]

-- Inside the partial last cell the right knot is H. The value at 5/8
-- is halfway between 1/2 and H = 3/4 in every coordinate.
example (A : AdaptiveRule M) (ω : Noise M.toSamplerData 0) (i : Coord m l) :
    polygon (3/4) 2 (A.scaled F 0 ω) (5/8) i =
      (1/2) * A.scaled F 0 ω (1/2) i + (1/2) * A.scaled F 0 ω (3/4) i := by
  norm_num [polygon, min_def]

-- Any fixed tolerance, at the actual first strict hit, with no index cap.
example (hκ : 0 < κ) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t)
    (hc : remainderCentre M t = δ * deadCentre M t) (hH : t < H)
    (A : AdaptiveRule M) (hA : A = rawRule M κ ∨ A = rawOracleRule M κ) :
    (∀ n, AEMeasurable (fun ω => A.hitIndex n ω δ) (runLaw M.toSamplerData n)) ∧
    (∀ n ω, A.hitExists n ω δ) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(A.hitIndex n ω δ : ℝ) / population n - t|}) atTop (𝓝 0)) ∧
    TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (A.totalAtIndex n ω (A.hitIndex n ω δ) - M.evidence))
      atTop id (runLaw M.toSamplerData)
        (gaussianReal 0 (rawJointCov M κ F t .evidence t .evidence).toNNReal) := by
  obtain ⟨_,_,_,_,_,both⟩ := adaptiveGeneralJointCLT M κ F H hκ (ht.le.trans hH.le)
  obtain ⟨u,_,_,unique,hm,he,limit⟩ := (both A hA).stopped δ hδ
  obtain rfl := unique t ht hc
  exact ⟨hm,he,limit hH⟩

end AdaptiveJoint

section AdaptiveSpecialExamples
variable {d m l : ℕ} (M : Model d) {κ H : ℝ}

-- Every selection on the N = 2 row uses the fallback. The sole survivor
-- has zero empirical covariance for every cloud and every fresh order.
example (hκ : 0 < κ) (k : ℕ) (X : Label 0 → Point d) (o : OrderCode 0) :
    (rawRule M κ).select 0 k X o = gaussianSchedule M 1 := by
  let : NeZero d := ⟨by have := M.dim; omega⟩
  have hz (Y : Fin (0+1) → Point d) : empiricalCov Y = 0 := by
    ext i j
    simp [empiricalCov, survivorCenter]
  rw [rawRule_select, rawMatrix, rawFit_eq_ite_det hκ, hz, Matrix.det_zero, ite_eq_left rfl]

-- If the initial cloud repeats one point, all survivors coincide at the
-- first selection. The fit is singular for every population and fresh order.
example (hκ : 0 < κ) (n : ℕ) (x : Point d) (e : ℕ → EventNoise M.toSamplerData n) :
    let A := rawRule M κ
    let ω : Noise M.toSamplerData n := (fun _ => x, e)
    let X := A.live n ω 0
    let o := (e 0).1
    let Y := X ∘ (victim M.toSamplerData X o).succAbove
    (∀ j : Fin (n+1), Y j = x) ∧ empiricalCov Y = 0 ∧ (empiricalCov Y).det = 0 ∧
      rawMatrix M κ X o = 1 ∧ A.select n 0 X o = gaussianSchedule M 1 := by
  intro A ω X o Y
  let : NeZero d := ⟨by have := M.dim; omega⟩
  have hy (j : Fin (n+1)) : Y j = x := rfl
  have hcentre (i : Fin d) : survivorCenter Y i = x i := by
    simp [survivorCenter, hy]
    field_simp
  have hz : empiricalCov Y = 0 := by
    ext i j
    simp [empiricalCov, hcentre, hy]
  have hd : (empiricalCov Y).det = 0 := by rw [hz, Matrix.det_zero]
  have hm : rawMatrix M κ X o = 1 := by
    change rawFit κ n Y = 1
    rw [rawFit_eq_ite_det hκ, ite_eq_left hd]
  exact ⟨hy, hz, hd, hm, (rawRule_select M κ n 0 X o).trans (by rw [hm])⟩

-- All N copies lie on the initial cutoff. A strict historical cut counts
-- none, whereas the live mean minus that cut retains the full mark.
example (A : AdaptiveRule M) (n : ℕ) (x : Point d) (e : ℕ → EventNoise M.toSamplerData n)
    (f : Point d → ℝ) :
    let ω : Noise M.toSamplerData n := (fun _ => x, e)
    let q := A.currentMass n ω 0
    q = M.mass x ∧ (∀ j : Label n, M.mass (A.live n ω 0 j) = q) ∧
      A.recordMean n ω 0 (cutTest M q f) = 0 ∧
      A.liveMean n ω 0 f - A.recordMean n ω 0 (cutTest M q f) = f x := by
  intro ω q
  have hq : q = M.mass x := (A.mass_deleted_succ n ω 0).symm
  have hx (j : Label n) : A.live n ω 0 j = x := rfl
  have hc : A.recordMean n ω 0 (cutTest M q f) = 0 := by
    simp [AdaptiveRule.recordMean, AdaptiveRule.liveMean, cutTest, hx, hq]
  refine ⟨hq, fun _ => hq.symm, hc, ?_⟩
  rw [hc, sub_zero]
  simp [AdaptiveRule.liveMean, hx, Label]
  field_simp

-- Adding likelihood twice creates two distinct record slots for the same
-- test. Their contrast and the constant live mark are both point masses
-- at zero under one joint law, including at the singleton horizon.
example (F : Tests M m l) (hκ : 0 < κ) (hH : 0 ≤ H) :
    let G := evidenceTests M (evidenceTests M F)
    ∃ ν : ProbabilityMeasure (LimitPaths H (Coord (m+2) l)),
      RawGaussianLaw M κ G H ν ∧
      RawConclusions (rawRule M κ) κ G H ν ∧ RawConclusions (rawOracleRule M κ) κ G H ν ∧
      ν.toMeasure.map (fun w => w ⟨0, le_rfl, hH⟩ (.cut G.oneIndex)) = Measure.dirac 0 ∧
      ∀ t : ClockInterval H,
        ν.toMeasure.map (fun w => w t (.record 0) - w t (.record (Fin.succ 0))) = Measure.dirac 0 ∧
        ν.toMeasure.map (fun w => w t (.live G.oneIndex)) = Measure.dirac 0 := by
  intro G
  obtain ⟨_, _, hC, ν, hG, both⟩ := adaptiveGeneralJointCLT M κ G H hκ hH
  refine ⟨ν, hG, both _ (.inl rfl), both _ (.inr rfl), ?_, fun t => ?_⟩
  · let t : ClockInterval H := ⟨0, le_rfl, hH⟩
    have hz : rawJointCov M κ G t (.cut G.oneIndex) t (.cut G.oneIndex) = 0 := by
      simp [t, rawJointCov, projectField, G.one_eq, cutTest_r_zero, rawXiCov,
        rawBackward_eq_of_le M κ (le_refl (0:ℝ)), testCov]
    simpa only [Fin.sum_univ_one, one_mul, hz, Real.toNNReal_zero, gaussianReal_zero_var] using
      (hG.2 1 (fun _ => t) (fun _ => .cut G.oneIndex) (fun _ => 1)).2
  constructor
  · have h := (hG.2 2 (fun _ => t) ![.record 0, .record (Fin.succ 0)] ![1, -1]).2
    have h₀ : G.record 0 = M.likelihood := rfl
    have h₁ : G.record 1 = M.likelihood := rfl
    simpa [Fin.sum_univ_two, h₀, h₁, rawJointCov, projectField,
      sub_eq_add_neg, gaussianReal_zero_var] using h
  · have hz : rawJointCov M κ G t (.live G.oneIndex) t (.live G.oneIndex) = 0 := by
      rcases t.2.1.eq_or_lt with ht | ht
      · simp [rawJointCov, projectField, liveProjection, G.one_eq, ← ht, rawXiCov,
          rawBackward_eq_of_le M κ (le_refl (0:ℝ)), testCov]
      · have hmass : r t ∈ Ioo (0:ℝ) 1 :=
          ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)⟩
        simp [rawJointCov, projectField, liveProjection, G.one_eq, ht.ne', hC.surface_unit _ hmass]
    simpa [Fin.sum_univ_one, hz, gaussianReal_zero_var] using
      (hG.2 1 (fun _ => t) (fun _ => .live G.oneIndex) (fun _ => 1)).2

end AdaptiveSpecialExamples
