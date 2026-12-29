module

public import ParticleTimeEnergyProfile
public import ParticleTimeEnergyGrowth
import MassGeometry

/-! # An energy controlling a complementary coordinate

Suppose the potential adds a nondecreasing function of one component
of squared distance to the full squared distance. A strict record above
the initial point bounds that component. The energy only has to control
the remaining squared distance, regardless of the added function's growth.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter NestedSampling
namespace ParticleReview.Shrinking

/-- The two components need only be nonnegative and cover the squared
norm. The component in the potential may be a squared projection. -/
theorem meshEnergyRegion_component {d : ℕ} (M : Model d)
    {U E : Point d → ℝ} {F : ℝ → ℝ}
    (hU : ∀ x, U x ∈ Icc (0:ℝ) (‖x‖^2)) (hE : ∀ x, ‖x‖^2 ≤ U x + E x)
    (hF : MonotoneOn F (Ici 0)) (hV : ∀ x, M.V x = ‖x‖^2 + F (U x)) :
    MeshEnergyRegion M E := by
  intro B hB
  obtain ⟨G,hG,hg⟩ := time_energy_growth (by norm_num : (0:ℝ) < 1/2)
    (0 : Point d) (B+2) (by positivity)
  refine ⟨G,hG,?_⟩
  filter_upwards [hg] with n hn
  refine ⟨_,measurableSet_le (by fun_prop) measurable_const,hn.1,hn.2,?_⟩
  intro x y hx hy he
  have hpot := (M.mass_lt_iff_potential_lt _ _).mp ((M.likelihood_lt_iff_mass_lt _ _).mp hy)
  rw [hV y,hV x] at hpot
  have hu : U y ≤ ‖x‖^2 := by
    by_contra! h
    have hf := hF (hU x).1 (hU y).1 ((hU x).2.trans h.le)
    linarith only [hpot,hf,h,(hU y).2]
  have hN : 0 < population n := by unfold population; positivity
  have h₁ : U y ≤ exp ((B+2)*population n) := by
    refine (hu.trans (pow_le_pow_left₀ (norm_nonneg x) hx 2)).trans ?_
    rw [← exp_nat_mul,Nat.cast_ofNat]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hB]) hN.le)
  have h₂ : exp (B*population n) ≤ exp ((B+2)*population n) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hN.le)
  change 1/2 * ‖y-(0:Point d)‖^2 ≤ 3 * exp ((B+2)*population n)
  rw [sub_zero]
  linarith only [hE y,h₁,h₂,he,exp_pos ((B+2)*population n)]

/-- In two dimensions, energy in the second coordinate suffices when
the unrestricted extra growth is in the first coordinate. -/
theorem meshEnergyRegion_axis (M : Model 2) {F : ℝ → ℝ}
    (hF : MonotoneOn F (Ici 0))
    (hV : ∀ x : Point 2, M.V x = ‖x‖^2 + F ((x 0)^2)) :
    MeshEnergyRegion M (fun x => (x 1)^2) := by
  have hs (x : Point 2) : ‖x‖^2 = (x 0)^2 + (x 1)^2 := by
    simp only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]
  refine meshEnergyRegion_component M (U := fun x => (x 0)^2) ?_ (fun x => (hs x).le) hF hV
  intro x
  exact ⟨sq_nonneg _,(le_add_of_nonneg_right (sq_nonneg (x 1))).trans_eq (hs x).symm⟩

end ParticleReview.Shrinking
