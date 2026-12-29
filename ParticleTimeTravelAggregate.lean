module

public import ParticleTimeSeparationAggregate
public import ParticleTimeTravelUnit
public import ParticleTimeTravelLocal

/-! # The geometric estimate and its application to a subpolynomial ratio -/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

theorem time_separation_aggregate (hd : 0 < d) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ k : ℕ, ∀ L : ℝ, 1 ≤ L →
      TimeSeparationAggregate d L (3*(A*L^k)) := by
  obtain ⟨A,hA,k,h⟩ := time_separation_aggregate_chain d
  refine ⟨A,hA,k,fun L hL => time_travel_unit hd ?_ (by positivity)⟩
  intro C he
  exact h L hL C (by rw [he]; positivity)

/-- Local sampler estimates for a single epoch, with no path hypothesis. -/
def MeshTravelSteps (M : Model d) (δ : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ L : ℕ → ℝ, (∀ p : ℕ, ∀ᶠ n in atTop, L n ^ p ≤ population n) ∧
    ∀ᶠ n in atTop, ∃ (l : ℕ) (R u γ : ℝ),
    0 < l ∧ 0 ≤ R ∧ 0 < u ∧ 0 < γ ∧ 8*R ≤ L n*u ∧ 1 ≤ L n ∧
    (l:ℝ) ≤ exp (C*population n) ∧ R ≤ exp (C*population n) ∧
    u⁻¹ ≤ exp (C*population n) ∧ γ⁻¹ ≤ exp (C*population n) ∧
    Nonempty (TravelEpoch M (δ n) n l R u γ)

theorem meshTravelBound_of_steps (M : Model d) {δ : ℕ → ℝ} (h : MeshTravelSteps M δ) :
    MeshTravelBound M δ := by
  obtain ⟨A,hA,k,ha⟩ := time_separation_aggregate ((by decide : 0 < 2).trans_le M.dim)
  obtain ⟨C,hC,L,hp,hs⟩ := h
  let D := max C (9*A*4^k)
  apply meshTravelBound_of_local
  refine ⟨D,hC.trans (le_max_left ..),?_⟩
  filter_upwards [hp (k+1),hs] with n hn ht
  obtain ⟨l,R,u,γ,hl,hR,hu,hγ,hb,hL,h1,h2,h3,h4,hE⟩ := ht
  have hN : 0 < population n := by unfold population; positivity
  have hD := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (show C ≤ D from le_max_left ..) hN.le)
  have ht : 1 ≤ 2*L n+2 := by linarith
  have hQ : 1 ≤ A*(2*L n+2)^k := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ ht)
  refine ⟨l,R,u,γ,L n,3*(A*(2*L n+2)^k),hl,hR,hu,hγ,hb,hL,by linarith only [hQ],h1.trans hD,h2.trans hD,
    h3.trans hD,h4.trans hD,?_,ha _ ht,hE⟩
  calc
    _ ≤ 3*L n*(3*(A*(4*L n)^k)) := by
      gcongr <;> linarith
    _ = 9*A*4^k * (L n)^(k+1) := by rw [mul_pow]; ring
    _ ≤ D*population n := mul_le_mul (le_max_right ..) hn (by positivity)
      (zero_le_one.trans hC |>.trans (le_max_left ..))

end ParticleReview.Shrinking
