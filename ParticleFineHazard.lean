module

public import ParticleFineHazardWalk
public import ParticleOccupancyReciprocalCount
import CutoffDynamics
import MetropolisBirth

/-! # The conditional entrance hazard for an empty strict cut

Condition on the current live ensemble and the fresh deletion order.
All surviving labels are counted, including copies at the deletion
threshold. The approximation is uniform in the row and event number. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d}

private theorem fine_survivor_average {n : ℕ} {F : Label n → ℝ} {a b : ℝ}
    (h : ∀ j, |F j - a| ≤ b) (i : Label n) :
    |(∑ j : Fin (n+1), F (i.succAbove j)) / (n+1 : ℝ) - a| ≤ b := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have he : (n+1 : ℝ)*a = ∑ _ : Fin (n+1), a := by simp
  rw [he,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ =>
    h (i.succAbove j)).trans_eq (by simp [mul_comm]))

/-- The absolute error at rank t and current maximum q is at most
C q^(1/d) t whenever the current cloud is outside the target. -/
theorem fine_hazard_power (hx : M.V x = 0) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ {t : ℝ}, 0 < t →
      ∀ (n k : ℕ) (ω : Noise M.toSamplerData n), currentMass M n ω k ≤ b →
      strictCount M t n ω k = 0 →
      |survivorBirthMean M.toSamplerData (live M.toSamplerData n ω k) (ω.2 k).1 (rankMark M t)
        - fineRate M x * t| ≤ C * (currentMass M n ω k)^(1/(d:ℝ)) * t := by
  obtain ⟨C,hC,h⟩ := fine_walk_hazard M hx
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  refine ⟨C,b,hC,hb,?_⟩
  intro t ht n k ω hq hz
  let D := M.toSamplerData
  let X := live D n ω k
  let i := victim D X (ω.2 k).1
  let q := currentMass M n ω k
  have he : M.mass (X i) = q :=
    ProofPlan.revealedMass_succ M M.likelihood_lt_iff_mass_lt n ω k
  have hout (j : Label n) : t ≤ M.mass (X j) := by
    have hj : rankMark M t (X j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun u _ => rankMark_nonneg M t (X u))).mp hz j (Finset.mem_univ j)
    exact le_of_not_gt fun h => one_ne_zero ((show rankMark M t (X j) = 1 from ite_eq_left h).symm.trans hj)
  have hm := hb' (show q ∈ Ioc (0:ℝ) b from ⟨(ht.trans_le (hout i)).trans_eq he,hq⟩) ht
  refine fine_survivor_average (F := fun j : Label n => walkTest M.toSamplerData
    (M.likelihood (X i)) (rankMark M t) (X j)) ?_ i
  intro j
  rw [walkTest_eq_replacementTest M M.likelihood_lt_iff_mass_lt _ _
    (rankMark_measurable M t) (rankMark_bound M t),he]
  exact hm (X j) (hout j) (mass_live_le_currentMass M n ω k j)

/-- Uniform relative error for one birth, from the exact Gaussian
survivor prediction before the first entry into the strict cut. -/
theorem fine_hazard (hx : M.V x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ {t : ℝ}, t ∈ Ioo (0:ℝ) b →
      ∀ (n k : ℕ) (ω : Noise M.toSamplerData n), currentMass M n ω k ≤ b →
      strictCount M t n ω k = 0 →
      |survivorBirthMean M.toSamplerData (live M.toSamplerData n ω k) (ω.2 k).1 (rankMark M t)
        - fineRate M x * t| ≤ ε*t := by
  obtain ⟨C,b,_,hb,h⟩ := fine_hazard_power M hx
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have ht : Tendsto (fun q : ℝ => C * q^(1/(d:ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (by positivity : 1 / (d:ℝ) ≠ 0),mul_zero] using
      ((show Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).rpow_const
        (Or.inr (by positivity : 0 ≤ 1 / (d:ℝ)))).const_mul C
  obtain ⟨a,ha,ha'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (ht.eventually_le_const hε)
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro t ht n k ω hq hz
  have hq' : t ≤ currentMass M n ω k := le_of_not_gt fun he =>
    (show 0 < population n by unfold population; positivity).ne (hz.symm.trans (strictCount_full he))
  exact (h ht.1 n k ω (hq.trans (min_le_right ..)) hz).trans
    (mul_le_mul_of_nonneg_right (ha' ⟨ht.1.trans_le hq',hq.trans (min_le_left ..)⟩) ht.1.le)

end ParticleReview.Shrinking
