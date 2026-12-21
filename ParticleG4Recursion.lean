module

public import ParticleG4Score
public import ParticleG4Endpoint
public import ParticleG4Target
import all ParticleFamilyRecursion

/-! # G4. Fixed-reset recursion on the original dependent live cloud

At reset each slot contributes a single mark product. Each subsequent
birth contributes a diagonal product and two ordered cross terms. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

def resetPair (n b j : ℕ) (ω : Noise M.toSamplerData n) (U V : ℝ → Point d → ℝ) :=
  ∑ a, resetRecord S n b j a ω (U (familyGrid n j)) *
    resetRecord S n b j a ω (V (familyGrid n j))

def resetQuadratic (n b j : ℕ) (ω : Noise M.toSamplerData n) (U V : ℝ → Point d → ℝ) :=
  ∑ a, resetDecrement S n b j a ω U * resetDecrement S n b j a ω V

theorem resetPair_step (n b j : ℕ) (hj : b ≤ j) (ω : Noise M.toSamplerData n)
    (U V : ℝ → Point d → ℝ) :
    resetPair S n b (j+1) ω U V - resetPair S n b j ω U V =
      resetScore S n b j ω U V + resetScore S n b j ω V U +
      (U (familyGrid n (j+1)) (S.birth n ω (j+1)) *
        V (familyGrid n (j+1)) (S.birth n ω (j+1)) - resetQuadratic S n b j ω U V) := by
  let p := resetFamily S n ω b j (parentLabel S n j ω)
  let X a := resetBefore S n b j a ω U
  let Y a := resetBefore S n b j a ω V
  let D a := resetDecrement S n b j a ω U
  let E a := resetDecrement S n b j a ω V
  have he := update_sum p X Y D E (U (familyGrid n (j+1)) (S.birth n ω (j+1)))
    (V (familyGrid n (j+1)) (S.birth n ω (j+1)))
  simp only [X,Y,D,E,p,resetDecrement,resetBefore,add_sub_cancel] at he
  unfold resetPair
  simp only [resetRecord_succ S n b j hj]
  exact he

variable {l t B : ℝ} {U V : ℝ → Point d → ℝ}

theorem resetQuadratic_small (b : ℕ → ℕ) (h : FamilyCurve S t U B) (g : FamilyCurve S t V B) :
    FamilySmall M (fun n ω => (∑ j ∈ Finset.Ico (b n) (completed n t),
      resetQuadratic S n (b n) j ω U V) / population n) := by
  apply (resetSmall_mesh S h.time b (t * B^2)).mono
  intro n ω
  let N := population n
  let K := completed n t
  have hN : 0 < N := by unfold N population; positivity
  have hK : (K:ℝ) ≤ N*t := Nat.floor_le (mul_nonneg hN.le h.time)
  let D a := resetRecordCount S n (b n) K a ω
  have hB := h.pos
  have hb (j) (hj : j ∈ Finset.range K) :
      |resetQuadratic S n (b n) j ω U V| ≤ (B/N)^2 * ∑ a, D a^2 := by
    have hj' := Finset.mem_range.mp hj
    rw [resetQuadratic,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun a _ => ?_)
    have hd := resetRecordCount_mono S n (b n) a ω hj'.le
    have hx := (resetDecrement_bound S h n (b n) j hj' a ω).trans
      (mul_le_mul_of_nonneg_left hd (by change 0 ≤ B/N; positivity))
    have hy := (resetDecrement_bound S g n (b n) j hj' a ω).trans
      (mul_le_mul_of_nonneg_left hd (by change 0 ≤ B/N; positivity))
    rw [abs_mul,← mul_pow,sq]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  rw [abs_div,abs_of_pos hN]
  have hs : Finset.Ico (b n) K ⊆ Finset.range K :=
    fun _ hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  apply (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans
      (Finset.sum_le_sum hb))) hN.le).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hp := Finset.sum_nonneg (s := Finset.univ) fun a _ => sq_nonneg (D a)
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK
    (by positivity : 0 ≤ (B/N)^2 * ∑ a, D a^2)) hN.le).trans_eq
  change N * t * ((B/N)^2 * ∑ a, D a^2) / N =
    t * B^2 / N * ((∑ a, D a^2) / N)
  field_simp

theorem resetPair_small (hrev : S.Reversible) (hlt : l ≤ t)
    (h : FamilyCurve S t U B) (g : FamilyCurve S t V B) :
    FamilySmall M (fun n ω =>
      (∑ a, resetRecord S n (completed n l) (completed n t) a ω (U t) *
        resetRecord S n (completed n l) (completed n t) a ω (V t)) / population n -
        splitProductRow S n ω l t U V) := by
  let b n := completed n l
  apply ((resetEndpoint_small S b h g).add (((resetScore_small S hrev b h g).add
    (resetScore_small S hrev b g h)).sub (resetQuadratic_small S b h g))).congr
  intro n ω
  have hk : b n ≤ completed n t :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hlt (by unfold population; positivity))
  have he := Finset.sum_Ico_sub (fun j => resetPair S n (b n) j ω U V) hk
  rw [Finset.sum_congr rfl (fun j hj => resetPair_step S n (b n) j (Finset.mem_Ico.mp hj).1 ω U V),
    Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib] at he
  simp only [resetPair,resetRecord_self] at he
  unfold splitProductRow
  dsimp only [b] at *
  rw [← add_div,← sub_div,← add_div,← sub_div]
  congr 1
  linarith only [he]

end ParticleReview
