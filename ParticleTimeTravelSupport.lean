module

public import ParticleTimeEnergyDefs
public import CutoffDynamics
import PriorMass
import PotentialConvexity
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-! # A supporting direction for a separated point

The cut after a completed event is the full closed sublevel of the
potential, including every maximizing mass tie. A point at positive
distance from it admits a supporting direction. Nesting preserves this bound.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
open scoped InnerProductSpace
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

theorem time_travel_direction {C : Set (Point d)} (hc : Convex ℝ C)
    (hf : IsClosed C) (hne : C.Nonempty) {y : Point d} {u : ℝ}
    (hu : 0 < u) (hd : ∀ x ∈ C, u ≤ ‖y-x‖) :
    ∃ v : Point d, ‖v‖ ≤ 1 ∧ ∀ x ∈ C, ⟪v,x⟫_ℝ ≤ ⟪v,y⟫_ℝ - u := by
  obtain ⟨z,hz,he⟩ := exists_norm_eq_iInf_of_complete_convex hne hf.isComplete hc y
  have ht := (norm_eq_iInf_iff_real_inner_le_zero hc hz).mp he
  have hp := hu.trans_le (hd z hz)
  refine ⟨‖y-z‖⁻¹ • (y-z),?_,fun x hx => ?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']
  have hl := ht x hx
  have h1 := real_inner_self_eq_norm_sq (y-z)
  rw [inner_sub_right] at hl h1
  rw [real_inner_smul_left,real_inner_smul_left,le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,
    ← mul_sub,
    le_inv_mul_iff₀ hp]
  nlinarith only [hl,h1,mul_le_mul_of_nonneg_left (hd z hz) hp.le]

/-- The maximum live mass defines the closed feasible region, even at a tie. -/
def timeTravelCut (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) : Set (Point d) :=
  {x | M.mass x ≤ currentMass M n ω j}

theorem time_travel_mem (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) (a : Label n) :
    live M.toSamplerData n ω j a ∈ timeTravelCut M n ω j :=
  mass_live_le_currentMass M n ω j a

theorem time_travel_origin {z : Point d} (hz : M.V z = 0)
    (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) :
    z ∈ timeTravelCut M n ω j := by
  have h : 0 ≤ M.mass (live M.toSamplerData n ω j 0) := ENNReal.toReal_nonneg
  exact ((M.mass_eq_zero_iff z).mpr hz).le.trans
    (h.trans (mass_live_le_currentMass M n ω j 0))

theorem time_travel_nested (n : ℕ) (ω : Noise M.toSamplerData n) :
    Antitone (timeTravelCut M n ω) :=
  fun _ _ h _ hy => le_trans hy (antitone_currentMass M n ω h)

theorem time_travel_cut_convex (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) :
    Convex ℝ (timeTravelCut M n ω j) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a => M.mass (live M.toSamplerData n ω j a))
  let x := live M.toSamplerData n ω j i
  have he : timeTravelCut M n ω j = {y | M.V y ≤ M.V x} := by
    ext y
    change M.mass y ≤ currentMass M n ω j ↔ _
    rw [show currentMass M n ω j = M.mass x from hi]
    exact not_lt.symm.trans ((not_congr (M.mass_lt_iff_potential_lt x y)).trans not_lt)
  rw [he]
  simpa using M.strictConvexOn_potential.convexOn.convex_le (M.V x)

theorem time_travel_cut_direction (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ)
    {y : Point d} {u : ℝ} (hu : 0 < u)
    (hd : ∀ x ∈ timeTravelCut M n ω j, u ≤ ‖y-x‖) :
    ∃ v : Point d, ‖v‖ ≤ 1 ∧ ∀ x ∈ timeTravelCut M n ω j, ⟪v,x⟫_ℝ ≤ ⟪v,y⟫_ℝ - u :=
  time_travel_direction (time_travel_cut_convex M n ω j)
    (isClosed_le M.continuous_mass continuous_const) ⟨_,time_travel_mem M n ω j 0⟩ hu hd

end ParticleReview.Shrinking
