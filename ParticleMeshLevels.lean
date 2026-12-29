module

public import ParticleMeshTelescope

/-! # Successive half-open cells for nondecreasing deterministic levels -/

@[expose] public section
noncomputable section
namespace ParticleReview.Shrinking
variable {m : ℕ} {A : ℕ → ℝ}

theorem meshLevels_sum (hA : A 0 = 0) (Y : ℝ → ℝ) (hz : Y 0 = 0) (i : Fin m) :
    ∑ j ∈ Finset.Iic i, (Y (A (j.val+1)) - Y (A j.val)) = Y (A (i.val+1)) := by
  have hs : Finset.Iic i = Finset.univ.filter (fun j : Fin m => j ≤ i) := by ext; simp
  have hf : (Finset.range m).filter (fun j => j ≤ i.val) = Finset.range (i.val+1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs, Finset.sum_filter]
  refine Eq.trans (Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    if j ≤ i.val then Y (A (j+1)) - Y (A j) else 0) m) ?_
  rw [← Finset.sum_filter, hf, Finset.sum_range_sub (fun j => Y (A j)), hA, hz, sub_zero]

theorem meshLevels_disjoint (hm : Monotone A) (i j : Fin m) (h : i ≠ j) :
    A (i.val+1) ≤ A j.val ∨ A (j.val+1) ≤ A i.val :=
  (lt_or_gt_of_ne h).imp (fun e => hm (Fin.lt_def.mp e)) (fun e => hm (Fin.lt_def.mp e))

end ParticleReview.Shrinking
