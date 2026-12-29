module

public import ParticleTimeTravelScale

/-! # Positive mesh moments from local estimates on surviving epochs

The hypotheses here involve only single epochs and an estimate on
finite sequences in a unit ball. In particular they do not ask for an
integrability or tail condition on the physical stopping time.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {x : Point d} {ρ : ℝ}

/-- Combined local assumptions with one common growth exponent. -/
def MeshTravelLocal (δ : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, ∃ (l : ℕ) (R u γ L Q : ℝ),
    0 < l ∧ 0 ≤ R ∧ 0 < u ∧ 0 < γ ∧ 8*R ≤ L*u ∧ 1 ≤ L ∧ 1 ≤ Q ∧
    (l:ℝ) ≤ exp (C*population n) ∧ R ≤ exp (C*population n) ∧
    u⁻¹ ≤ exp (C*population n) ∧ γ⁻¹ ≤ exp (C*population n) ∧
    (L+2)*Q ≤ C*population n ∧ TimeSeparationAggregate d (2*L+2) Q ∧
    Nonempty (TravelEpoch M (δ n) n l R u γ)

theorem meshTravelBound_of_local (hloc : MeshTravelLocal M δ) : MeshTravelBound M δ := by
  obtain ⟨z,hz⟩ := M.minimum_zero
  obtain ⟨C,hC,h⟩ := hloc
  refine ⟨10*C,by linarith,?_⟩
  filter_upwards [h,time_travel_scale (r := ‖z‖) hC] with n hn hs
  obtain ⟨l,R,u,γ,L,Q,hl,hR,hu,hγ,hL',hL,hQ,hlc,hRc,huc,hγc,ht,ha,⟨E⟩⟩ := hn
  obtain ⟨h4,hr,hh,he⟩ := hs
  let N := population n
  have hN : 0 < N := by unfold N population; positivity
  have hm := time_travel_epoch M hz hl hR hu hγ (by positivity : 0 < 3*N^2)
    hL' hL hQ ha E
  have hb := timeTravelFactor_le h4 hR hu (by positivity : 0 ≤ 3*N^2)
    hγ (norm_nonneg z) hlc hRc huc hh hγc hr (exp_le_exp.mpr ht)
  have hp : exp (C*N)^10 = exp (10*C*N) := by
    rw [← exp_nat_mul,Nat.cast_ofNat,mul_assoc]
  refine (measureReal_mono ?_).trans (hm.trans he)
  intro ω hw
  have h0 : 0 ≤ timeEnergyMax M (fun y => ‖y‖) n ω 0 :=
    le_trans (norm_nonneg _) (le_timeEnergyMax M (fun y => ‖y‖) n ω 0 0)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hb.trans_eq hp)
    (show 0 ≤ 1+timeEnergyMax M (fun y => ‖y‖) n ω 0 by positivity)) hw

variable (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
  (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
include hδ hr hρ ht

theorem mesh_time_moments_of_local (hx : M.V x = 0) (hdim : 4*M.b ≤ (d:ℝ))
    (h : MeshTravelLocal M δ) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id :=
  mesh_time_moments_of_travel M hx hδ hr hρ ht hdim (meshTravelBound_of_local M h)

theorem mesh_time_gaussian_moments_of_local (hlt : (d:ℝ) < 4*M.b)
    (h : MeshTravelLocal M δ) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) id :=
  mesh_time_gaussian_moments_of_travel M hδ hr hρ ht hlt (meshTravelBound_of_local M h)

end ParticleReview.Shrinking
