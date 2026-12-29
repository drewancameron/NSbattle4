module

public import ParticleGrowingChildInnovation
public import ParticleGrowingQuadrature
public import ParticleGrowingDrivingDefs

/-! # Chronological expansion of a finite birth projection

Use the same test for the children of a batch and only include coordinates
whose terminal times reach its right endpoint (G2T.19–21). -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Growing
variable {d m n : ℕ} {M : Model d} (S : RefreshSchedule M) (k : Width n) {H : ℝ}

theorem batchInnovation_linearCombination (j : ℕ) (a : Fin m → ℝ) (g : Fin m → Point d → ℝ)
    (hg : ∀ i, Measurable (g i)) (bg : ∀ i, ∃ B, ∀ x, |g i x| ≤ B) (ω : Noise M k) :
    batchInnovation S k j (fun x => ∑ i, a i * g i x) ω =
      ∑ i, a i * batchInnovation S k j (g i) ω := by
  let P := childLaw S k (live S k ω j) (ω.2 j).1
  have hi (i) : Integrable (g i) P := by
    obtain ⟨C,b⟩ := bg i
    exact .of_bound (hg i).aestronglyMeasurable C (ae_of_all _ b)
  have he : (∫ x, ∑ i, a i * g i x ∂P) = ∑ i, a i * ∫ x, g i x ∂P := by
    rw [integral_finsetSum _ fun i _ => (hi i).const_mul _]
    simp only [integral_const_mul]
  unfold P at he
  simp only [batchInnovation, innovation, prediction, he, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i b => a i * (g i (birth S k ω (j+1) b) - _))]
  exact Finset.sum_congr rfl fun _ _ => by simp only [mul_sub, Finset.sum_sub_distrib]

theorem chronological_projection (hH : 0 ≤ H)
    (t : Fin m → ClockInterval H) (f : Fin m → ℝ → Point d → ℝ)
    (hf : ∀ i s, s ∈ Icc 0 H → Measurable (f i s))
    {B : ℝ} (hb : ∀ i s, s ∈ Icc 0 H → ∀ x, |f i s x| ≤ B)
    (a : Fin m → ℝ) (ω : Noise M k) :
    (∑ q ∈ Finset.range (completed k H * width k), childInnovation S k q
        (projectionTest k hH t f a (batchIndex k q)) ω) =
      ∑ i, a i * ∑ j ∈ Finset.range (completed k (t i)),
        batchInnovation S k j (f i (time k (j+1))) ω := by
  let b (j : ℕ) (i : Fin m) := if j < completed k (t i) then a i else 0
  let X (j : ℕ) (i : Fin m) := batchInnovation S k j (f i (time k (j+1))) ω
  have he (j) (hj : j ∈ Finset.range (completed k H)) :
      batchInnovation S k j (projectionTest k hH t f a j) ω = ∑ i, b j i * X j i := by
    have ht : time k (j+1) ∈ Icc 0 H :=
      ⟨time_nonneg k _,time_succ_le_of_lt_completed k (Finset.mem_range.mp hj)⟩
    have hq : (projIcc 0 H hH (time k (j+1)) : ℝ) = time k (j+1) :=
      congrArg Subtype.val (projIcc_of_mem hH ht)
    unfold projectionTest
    simp only [hq]
    exact batchInnovation_linearCombination S k j (b j) (fun i => f i (time k (j+1)))
      (fun i => hf i _ ht) (fun i => ⟨B,hb i _ ht⟩) ω
  rw [sum_childIndex]
  simp only [batchIndex_childIndex, childInnovation_index]
  change (∑ j ∈ Finset.range (completed k H),
    batchInnovation S k j (projectionTest k hH t f a j) ω) = _
  rw [Finset.sum_congr rfl he, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  have hT := Finset.range_subset_range.mpr (completed_mono k (t i).2.2)
  rw [← Finset.sum_subset hT (fun j _ hj => by
    change (if j < completed k (t i) then a i else 0) * X j i = 0
    simp [show ¬j < completed k (t i) from fun hh => hj (Finset.mem_range.mpr hh)])]
  exact Finset.sum_congr rfl fun j hj => by simp [b,X,Finset.mem_range.mp hj]

end ParticleReview.Growing
