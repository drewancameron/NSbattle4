module

public import ParticleG3Seed
public import ParticleFamilyCross
public import ParticleFamilyError

/-! # G3. Predictable weights on the centred seed increments

The unit birth test reduces the G1 weighted martingale estimate to the parent
choice. The multiplier may include a statistic of the surviving labels.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem familyCrossError_one (n k : ℕ) (ω : Noise M.toSamplerData n) (W : Label n → ℝ) :
    familyCrossError S n k ω W (fun _ => 1) =
      W (family S n ω k (parentLabel S n k ω)) - ∑ a, W a * seedShare S n k a ω := by
  have h1 (q x) : refreshProduct M S.moves q (fun _ => 1) x = 1 := by
    rw [← S.integral_walk q x (fun _ => 1) measurable_const (B := 1) (fun _ => by simp)]
    simp
  simp only [familyCrossError,familyCrossMean,h1,mul_one,seedShare,familySurvivorCount,
    ← mul_div_assoc,← Finset.sum_div,Finset.mul_sum]
  congr 2
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Label n)))]
  simp [mul_ite]

theorem seedInnovation_weighted_small {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (W : ∀ n, ℕ → Label n → Noise M.toSamplerData n → ℝ)
    (hW : ∀ n k, k < completed n t → ∀ a, Measurable[deletionSigma M.toSamplerData n k] (W n k a))
    (bW : ∀ n k, k < completed n t → ∀ a ω, |W n k a ω| ≤ B * familyRecordCount S n k a ω) :
    FamilySmall M (fun n ω => (∑ j ∈ Finset.range (completed n t),
      (W n j (family S n ω j (parentLabel S n j ω)) ω -
        ∑ a, W n j a ω * seedShare S n j a ω)) / population n) := by
  have h : 0 ≤ B+1 := by positivity
  have bW' (n k) (hk : k < completed n t) (a ω) :
      |W n k a ω| ≤ (B+1) * familyRecordCount S n k a ω :=
    (bW n k hk a ω).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (zero_le_one.trans (familyRecordCount_bounds S n k a ω).1))
  let f := fun (_ _ : ℕ) (_ : Point d) => (1:ℝ)
  have hf (n k) (_ : k < completed n t) : Measurable (f n k) := measurable_const
  have bf (n k) (_ : k < completed n t) (x) : |f n k x| ≤ B+1 := by simpa [f]
  have hlim := FamilySmall.of_limit (M := M)
    (X := fun n ω => (∑ j ∈ Finset.range (completed n t),
      familyCrossError S n j ω (fun a => W n j a ω) (f n j)) / population n)
    (fun n => (integrable_finsetSum _ fun j hj => integrable_familyCrossError S n j h
      (hW n j (Finset.mem_range.mp hj)) (bW' n j (Finset.mem_range.mp hj))
      (hf n j (Finset.mem_range.mp hj)) (bf n j (Finset.mem_range.mp hj))).div_const _)
    (familyCross_limit S ht h W f hW bW' hf bf)
  simpa only [f,familyCrossError_one] using hlim

end ParticleReview
