module

public import ParticleLocationSquare

/-! # Location ellipses aligned with the fitted covariance

For a two-dimensional matrix B, inverting its adjugate gives B / det B.
Reindexing each family by the adjugate therefore aligns longer axes with
larger fitted eigenvalues. The reindexing is an isometry of the entire
shape cube, preserving the density envelope and variation bound. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
open scoped Classical
namespace ParticleReview.Location
open Gate CurvedRidge

/-- The shape coding the adjugate of the symmetric matrix. -/
def adj (p : Shape) : Shape :=
  ![p 1,p 0,⟨1 - (p 2 : ℝ),sub_nonneg.mpr (p 2).2.2,sub_le_self _ (p 2).2.1⟩]

@[simp] theorem adj_adj (p : Shape) : adj (adj p) = p := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · apply Subtype.ext
    exact sub_sub_cancel 1 (p 2 : ℝ)

theorem dist_adj_le (p q : Shape) : dist (adj p) (adj q) ≤ dist p q := by
  refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
  fin_cases i
  · exact dist_le_pi_dist p q 1
  · exact dist_le_pi_dist p q 0
  · refine le_trans (le_of_eq ?_) (dist_le_pi_dist p q 2)
    rw [Subtype.dist_eq,Subtype.dist_eq]
    exact dist_sub_left _ _ _

theorem dist_adj (p q : Shape) : dist (adj p) (adj q) = dist p q :=
  le_antisymm (dist_adj_le p q) (by simpa only [adj_adj] using dist_adj_le (adj p) (adj q))

theorem isometry_adj : Isometry adj := Isometry.of_dist_eq dist_adj

theorem continuous_adj : Continuous adj := isometry_adj.continuous

@[simp] theorem a_adj (p : Shape) : a (adj p) = b p := rfl

@[simp] theorem b_adj (p : Shape) : b (adj p) = a p := rfl

@[simp] theorem c_adj (p : Shape) : c (adj p) = -c p := by
  change 1 - (p 2 : ℝ) - 1/2 = -((p 2 : ℝ) - 1/2)
  ring

@[simp] theorem det_adj (p : Shape) : det (adj p) = det p := by
  rw [det,a_adj,b_adj,c_adj,neg_sq,mul_comm,det]

theorem unmul_adj (p : Shape) (z : ℝ × ℝ) :
    unmul (adj p) z = (det p)⁻¹ • mul p z := by
  ext <;> simp only [unmul,a_adj,b_adj,c_adj,det_adj,mul,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,div_eq_inv_mul] <;> ring

theorem region_adj (p : Shape) :
    region (adj p) = (fun z => (det p)⁻¹ • mul p z) '' disc := by
  simp_rw [← unmul_adj]
  ext x
  constructor
  · intro hx
    exact ⟨mul (adj p) x,hx,unmul_mul _ _⟩
  · rintro ⟨z,hz,rfl⟩
    rw [region_eq,mem_preimage,mul_unmul]
    exact hz

theorem region_adj_volume (p : Shape) :
    volume.real (region (adj p)) = volume.real disc / det p := by
  rw [region_volume,det_adj]

theorem unmul_adj_law (p : Shape) :
    MeasurePreserving (fun z => (det p)⁻¹ • mul p z) (volume[|disc]) (volume[|region (adj p)]) := by
  simp_rw [← unmul_adj]
  exact unmul_law _

theorem weight_adj (A : Set (ℝ × ℝ)) (p : Shape) (x y : ℝ × ℝ) :
    weight A (adj p) x y =
      if y-x ∈ (fun z => (det p)⁻¹ • mul p z) '' disc then
        prior.real A * det p / volume.real disc else 0 := by
  simp only [weight,region_adj,det_adj]

theorem propose_adj (A : Set (ℝ × ℝ)) (p : Shape) (x z : ℝ × ℝ) :
    propose A (adj p) x z =
      if x + (det p)⁻¹ • mul p z ∈ inside A then x + (det p)⁻¹ • mul p z else x := by
  simp only [propose,unmul_adj]

theorem proposePair_adj (A : Set (ℝ × ℝ)) (p : Shape) (x z : (ℝ × ℝ) × ℝ) :
    proposePair A (adj p) x z =
      if x.1 + (det p)⁻¹ • mul p z.1 ∈ inside A then
        (x.1 + (det p)⁻¹ • mul p z.1,z.2) else x := by
  simp only [proposePair,unmul_adj]

namespace Family
variable {E : Type*} [MeasurableSpace E] {π : Measure E} (F : Family E π)

def aligned : Family E π where
  w p := F.w (adj p)
  measurable := F.measurable.comp ((continuous_adj.measurable.comp measurable_fst).prodMk
    measurable_snd)
  symm p := F.symm (adj p)
  nonneg p := F.nonneg (adj p)
  bound := F.bound
  one_le := F.one_le
  le p := F.le (adj p)
  mass p := F.mass (adj p)
  lip := F.lip
  pos := F.pos
  variation p q x := by
    simpa only [dist_adj] using F.variation (adj p) (adj q) x

@[simp] theorem aligned_w (p : Shape) (x y : E) : F.aligned.w p x y = F.w (adj p) x y := rfl

@[simp] theorem aligned_bound : F.aligned.bound = F.bound := rfl

@[simp] theorem aligned_lip : F.aligned.lip = F.lip := rfl

variable [IsProbabilityMeasure π]

theorem aligned_kernel (p : Shape) : F.aligned.kernel p = F.kernel (adj p) := rfl

theorem aligned_carried_kernel (p : Shape) :
    F.aligned.carried.kernel p = F.carried.kernel (adj p) := rfl

end Family

end ParticleReview.Location
