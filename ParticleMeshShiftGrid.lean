module

public import ParticleMeshMonomial
public import ParticleMeshCubeGrid

/-! # Moving the lower endpoint of the rank grid

The grid is read at the deterministic mesh index for mass u. Each
strict completed total is replaced by the increment over [l,l+a). -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- Powered-rank grid computed after removing the first l units of rescaled rank. -/
def meshShiftGrid (p u l : ℝ) (j n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  meshGrid p (meshWidth j) (meshSize j) u (fun a =>
    meshTotal M (l+a) n ω (meshIndex u n) - meshTotal M l n ω (meshIndex u n))

theorem meshShiftGrid_measurable (p u l : ℝ) (j n : ℕ) : Measurable (meshShiftGrid M p u l j n) := by
  unfold meshShiftGrid meshGrid
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have h := (measurable_meshTotal M (l + meshLevel p (meshWidth j) i) n (meshIndex u n)).sub
    (measurable_meshTotal M l n (meshIndex u n))
  exact (measurable_const.sub (measurable_const.min (h.div_const u))).const_mul _

/-- Exponential coordinates of the cumulative increments on a shifted grid. -/
def meshShiftCube (p u l : ℝ) (j n : ℕ) (ω : Noise M.toSamplerData n)
    (i : Fin (meshSize j)) : Set.Icc (0:ℝ) 1 :=
  ⟨Real.exp (-(meshTotal M (l + meshLevel p (meshWidth j) i.val) n ω (meshIndex u n) -
    meshTotal M l n ω (meshIndex u n))), Real.exp_nonneg _,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr
      (meshTotal_mono M (le_add_of_nonneg_right
        (Real.rpow_nonneg (mul_nonneg (by positivity) (meshWidth_pos j).le) _)) n ω _)))⟩

theorem meshShiftCube_measurable (p u l : ℝ) (j n : ℕ) :
    Measurable (meshShiftCube M p u l j n) :=
  Measurable.of_eval fun i => (((measurable_meshTotal M (l + meshLevel p (meshWidth j) i.val)
    n (meshIndex u n)).sub (measurable_meshTotal M l n (meshIndex u n))).neg.exp).subtype_mk

theorem meshShiftGrid_eq (p : ℝ) {u : ℝ} (hu : 0 < u) (l : ℝ) (j n : ℕ)
    (ω : Noise M.toSamplerData n) :
    meshShiftGrid M p u l j n ω =
      meshCubeGrid p (meshWidth j) (meshSize j) u (meshShiftCube M p u l j n ω) :=
  (meshCubeGrid_eq p (meshWidth j) (meshSize j) hu _ _ (fun _ => rfl)).symm

/-- The subtracted total at l cancels between successive grid values.
At the origin the shifted cumulative total vanishes exactly. -/
theorem meshShiftCube_product (p u l : ℝ) (j : ℕ) (k : Fin (meshSize j) → ℕ)
    (n : ℕ) (ω : Noise M.toSamplerData n) :
    (∏ i, (((meshShiftCube M p u l j n ω i).val : ℂ)^k i)) =
    ∏ i, meshIntervalLaplace M (l + meshLeft p (meshWidth j) i.val)
      (l + meshLevel p (meshWidth j) i.val) (meshLambda k i) n ω (meshIndex u n) := by
  have ht := mesh_telescope p (meshWidth j) k (fun a =>
    meshTotal M (l+a) n ω (meshIndex u n) - meshTotal M l n ω (meshIndex u n)) (by simp)
  simp only [sub_sub_sub_cancel_right] at ht
  simp only [meshShiftCube,meshIntervalLaplace,← Complex.ofReal_pow,← Real.exp_nat_mul,
    ← Complex.ofReal_prod,← Real.exp_sum,mul_neg,neg_mul,Finset.sum_neg_distrib]
  rw [ht]

set_option maxHeartbeats 600000 in
/-- At each finite grid, the limiting monomial transform is invariant
under every fixed nonnegative shift. -/
theorem meshShiftCube_limit {x : Point d} (hx : M.V x = 0) {p : ℝ} (hp : 0 < p)
    (u : ℝ) {l : ℝ} (hl : 0 ≤ l) (j : ℕ) (k : Fin (meshSize j) → ℕ) :
    Tendsto (fun n => ∫ ω, ∏ i, (((meshShiftCube M p u l j n ω i).val : ℂ)^k i)
      ∂runLaw M.toSamplerData n) atTop (𝓝 (meshGridTransform M x p (meshWidth j) k)) := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hh := meshWidth_pos j
  have h := mesh_disjoint_joint M hx (Finset.univ : Finset (Fin (meshSize j)))
    (L := fun i => l + meshLeft p (meshWidth j) i.val)
    (A := fun i => l + meshLevel p (meshWidth j) i.val)
    (fun i => add_nonneg hl (meshLeft_nonneg hp hh i.val))
    (fun i => add_le_add_right (meshLeft_le hp hh i.val) l) (meshLambda_nonneg k)
    (fun _ _ hij => (lt_or_gt_of_ne hij).imp
      (fun h => add_le_add_right (meshLevel_le_left hp hh (Fin.lt_def.mp h)) l)
      (fun h => add_le_add_right (meshLevel_le_left hp hh (Fin.lt_def.mp h)) l))
    (K := fun n _ => meshIndex u n) (fun _ => measurable_const)
    (fun y => (meshIndex_late u y).mono fun _ e _ => e)
    (δ := fun n => (population n)⁻¹) (fun n => by unfold population; positivity)
    hN.inv_tendsto_atTop 0
  simp_rw [meshShiftCube_product]
  simpa [meshGridTransform] using h

end ParticleReview.Shrinking
