module

public import ParticleMeshFlowEnds
public import ParticleMeshFlowDrift
public import ParticleMeshFlowAnalysis
public import ParticleMeshFlowLimit
public import ParticleMeshTaylor
public import ParticleMeshCumulants

/-! # Count test for a half-open interval of rescaled ranks -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {x : Point d} {l a t : ℝ}

theorem meshExponent_expansion (M : Model d) (x : Point d) (ht : 0 ≤ t) :
    |meshExponent M x t - t + (t^2/2)*rareCoefficient M x| ≤ t^3 :=
  meshExponent_taylor M x (meshScale_mean M x) (meshScale_second M x) ht

def meshTest (hx : M.V x = 0) (hlower : 0 ≤ l) (hla : l ≤ a) (ht : 0 ≤ t) (J : ℕ) :
    MeshTest M.toSamplerData J := by
  let hl := meshLog_nonneg M x J ht
  have ha := sub_nonneg.mpr hla
  have hi : ∀ s ≤ (J:ℝ), 0 ≤ meshImm M x (a-l) J t s :=
    fun _ hs => meshImm_nonneg M x ha J ht hs
  have h := meshFlow_drift hx hlower hla hl hi (meshFlow_step M x ha J ht)
  exact {
    value := meshIntervalFlow M x l a J t
    adapted := meshIntervalFlow_adapted M x l a J t
    bound := meshIntervalFlow_bound M x l a J t hl hi
    drift := h.1
    variation := h.2
    factor := meshFactor M x l a J t
    measurable := meshFactor_measurable M x l a J t
    contract := meshFactor_contract M x l a J t (hl 0)
    rare := meshFactor_rare M x l a J t hlower hla (hl 0)
    coeff := meshCoeff M x (a-l) J t
    coeff_le := meshCoeff_le M x (a-l) J t (hi 0 (Nat.cast_nonneg J))
    initial := meshFlow_initial M x l a J t }

def meshCentre (M : Model d) (x : Point d) (l a t : ℝ) (J : ℕ) : ℂ :=
  Real.exp (-meshImm M x (a-l) J t 0 - (a-l)*(1 - Real.exp (-meshLog M x J t 0)))

theorem meshTest_centre (hx : M.V x = 0) (hl : 0 ≤ l) (hla : l ≤ a) (ht : 0 ≤ t) (J : ℕ) :
    Tendsto (meshTest hx hl hla ht J).centre atTop (𝓝 (meshCentre M x l a t J)) :=
  meshFlow_centre M x l a J t hl hla

theorem meshCentre_limit (M : Model d) (x : Point d) (l a : ℝ) (ht : 0 ≤ t) :
    Tendsto (meshCentre M x l a t) atTop (𝓝 (Real.exp (-(a-l) * meshExponent M x t) : ℂ)) :=
  meshFlow_limit M x (a-l) ht

end ParticleReview.Shrinking
