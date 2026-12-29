module

public import ParticleMeshGrid

/-! # A finite sum after an index shift

The old sum pays at least one half on each of its first q terms. Past
those terms it dominates the new sum term by term after a shift by q,
up to an additive error on the first L new terms. The new terms vanish
from L on and the old terms vanish from m on. -/

@[expose] public section
noncomputable section
namespace ParticleReview.Shrinking

theorem mesh_shift_sum {f g : ℕ → ℝ} {w e : ℝ} {m q L : ℕ}
    (hw : 0 ≤ w) (hq : q ≤ m) (hl : L ≤ m)
    (hf : ∀ i, 0 ≤ f i) (hfirst : ∀ i < q, 1/2 ≤ f i)
    (hclose : ∀ i < L, g i ≤ f (i+q) + e)
    (hg : ∀ i, L ≤ i → g i = 0)
    (hstop : ∀ i, m ≤ i → f i = 0) :
    q*w/2 - L*w*e ≤ (∑ i ∈ Finset.range m, w * f i) - ∑ i ∈ Finset.range m, w * g i := by
  -- split the old sum at q
  have hsplit : ∑ i ∈ Finset.range m, f i
      = ∑ i ∈ Finset.range q, f i + ∑ i ∈ Finset.range (m-q), f (q+i) := by
    rw [← Finset.sum_range_add, Nat.add_sub_cancel' hq]
  -- the shifted old terms vanish from m-q on
  have htail : ∑ i ∈ Finset.range (m-q), f (q+i) = ∑ i ∈ Finset.range m, f (q+i) := by
    apply Finset.sum_subset (Finset.range_mono (Nat.sub_le m q))
    intro i _ hi
    exact hstop _ (by have := Finset.mem_range.not.1 hi; omega)
  have hshort : ∑ i ∈ Finset.range L, f (q+i) ≤ ∑ i ∈ Finset.range m, f (q+i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hl) (fun i _ _ => hf _)
  -- the new terms vanish from L on
  have hnew : ∑ i ∈ Finset.range L, g i = ∑ i ∈ Finset.range m, g i := by
    apply Finset.sum_subset (Finset.range_mono hl)
    intro i _ hi
    exact hg i (by have := Finset.mem_range.not.1 hi; omega)
  have hcmp : ∑ i ∈ Finset.range L, g i ≤ ∑ i ∈ Finset.range L, f (q+i) + L*e := by
    calc ∑ i ∈ Finset.range L, g i
        ≤ ∑ i ∈ Finset.range L, (f (q+i) + e) :=
          Finset.sum_le_sum (fun i hi => by
            rw [add_comm q i]; exact hclose i (Finset.mem_range.1 hi))
      _ = ∑ i ∈ Finset.range L, f (q+i) + L*e := by
          rw [Finset.sum_add_distrib]; simp
  have hhead : (q:ℝ)/2 ≤ ∑ i ∈ Finset.range q, f i := by
    calc (q:ℝ)/2 = ∑ _i ∈ Finset.range q, (1/2:ℝ) := by simp; ring
      _ ≤ ∑ i ∈ Finset.range q, f i :=
          Finset.sum_le_sum (fun i hi => hfirst i (Finset.mem_range.1 hi))
  have hmain : (q:ℝ)/2 - L*e
      ≤ ∑ i ∈ Finset.range m, f i - ∑ i ∈ Finset.range m, g i := by linarith
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub]
  have := mul_le_mul_of_nonneg_left hmain hw
  linarith

end ParticleReview.Shrinking
