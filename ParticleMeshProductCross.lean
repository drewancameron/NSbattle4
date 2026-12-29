module

public import ParticleMeshJointTest

/-! # Cross variation of a finite product of mesh tests

The increment of a finite product of mesh tests is bounded by the sum of the
increments of its factors, since every value has norm at most one. The summed
cross variation against another mesh test therefore vanishes whenever it does
for each factor. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

private theorem norm_prod_sub_prod_le_sum {ι : Type} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have he : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        (a j - b j) * ∏ i ∈ s, a i + b j * ((∏ i ∈ s, a i) - ∏ i ∈ s, b i) := by ring
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => ha i)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb j)).trans ih

/-- The summed cross variation of a finite product of mesh tests against
another mesh test vanishes when it does for every factor. -/
theorem mesh_product_cross (D : SamplerData d) (H : ℝ) {ι : Type} [DecidableEq ι]
    (s : Finset ι) (T : ι → MeshTest D H) (S : MeshTest D H)
    (h : ∀ i ∈ s, Tendsto (fun n => ∑ k ∈ Finset.range (completed n H),
      ∫ ω, ‖((T i).value n (k+1) - (T i).value n k) ω‖ *
        ‖(S.value n (k+1) - S.value n k) ω‖ ∂runLaw D n) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ k ∈ Finset.range (completed n H),
      ∫ ω, ‖(∏ i ∈ s, (T i).value n (k+1) ω) - (∏ i ∈ s, (T i).value n k ω)‖ *
        ‖(S.value n (k+1) - S.value n k) ω‖ ∂runLaw D n) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => ∑ i ∈ s, ∑ k ∈ Finset.range (completed n H),
      ∫ ω, ‖((T i).value n (k+1) - (T i).value n k) ω‖ *
        ‖(S.value n (k+1) - S.value n k) ω‖ ∂runLaw D n) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum s h
  refine squeeze_zero
    (fun n => Finset.sum_nonneg fun k _ => integral_nonneg fun ω =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun n => ?_) hs
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => ?_
  have hm (R : MeshTest D H) (j : ℕ) : Measurable (R.value n j) :=
    (R.adapted n j).mono ((completedFiltration D n).le j) le_rfl
  have hb (R : MeshTest D H) (ω : Noise D n) :
      ‖(R.value n (k+1) - R.value n k) ω‖ ≤ 2 := by
    rw [Pi.sub_apply]
    exact (norm_sub_le _ _).trans (by linarith [R.bound n (k+1) ω, R.bound n k ω])
  have hi (i : ι) : Integrable (fun ω => ‖((T i).value n (k+1) - (T i).value n k) ω‖ *
      ‖(S.value n (k+1) - S.value n k) ω‖) (runLaw D n) := by
    refine .of_bound (((hm (T i) (k+1)).sub (hm (T i) k)).norm.mul
      ((hm S (k+1)).sub (hm S k)).norm).aestronglyMeasurable 4 (ae_of_all _ fun ω => ?_)
    rw [norm_mul, norm_norm, norm_norm]
    calc _ ≤ (2:ℝ) * 2 := mul_le_mul (hb (T i) ω) (hb S ω) (norm_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  refine (integral_mono_of_nonneg
    (ae_of_all _ fun ω => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (integrable_finsetSum s fun i _ => hi i) (ae_of_all _ fun ω => ?_)).trans_eq
    (integral_finsetSum s fun i _ => hi i)
  exact (mul_le_mul_of_nonneg_right
    (norm_prod_sub_prod_le_sum s (fun i => (T i).value n (k+1) ω)
      (fun i => (T i).value n k ω) (fun i => (T i).bound n (k+1) ω)
      (fun i => (T i).bound n k ω)) (norm_nonneg _)).trans_eq (Finset.sum_mul _ _ _)

end ParticleReview.Shrinking
