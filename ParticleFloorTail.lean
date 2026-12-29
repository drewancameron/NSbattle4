module

public import ParticleFloorDet
public import ParticleFloorKernel
import all ParticleFloorKernel
import all KernelInvariance

/-! # Large covariance walks approach the identity at every seed

The first acceptance costs at most a determinant-dependent density ceiling
divided by the seed density. A fractional power gives a common envelope. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview
variable {d : ℕ} (M : Model d)

private theorem replicate_identity {Q : Measure (Point d)} [IsProbabilityMeasure Q]
    (a : ℝ) {f : Point d → ℝ} (hf : Measurable f) (hu : ∀ x, |f x| ≤ 1)
    (k : ℕ) (x : Point d) :
    |refreshProduct M (List.replicate k (randomWalkKernel M Q)) a f x - f x| ≤
      k * (2 * ∫ z, massAcceptance M a x (x+z) ∂Q) := by
  induction k with
  | zero => simp [refreshProduct]
  | succ k ih =>
    let R := randomWalkKernel M Q
    let u := refreshProduct M (List.replicate k R) a f
    have hr : ∀ T ∈ List.replicate k R, IsMarkovKernel T := by
      intro T ht
      rw [(List.mem_replicate.mp ht).2]
      unfold R
      infer_instance
    have hm : Measurable u := measurable_refreshProduct M _ hr a hf
    have hb : ∀ y, |u y| ≤ 1 := abs_refreshProduct_le M _ hr a hu
    rw [List.replicate_succ,Nat.cast_succ,add_comm (k:ℝ),add_mul,one_mul]
    change |refreshStep M (randomWalkKernel M Q) a u x - f x| ≤ _
    refine (abs_sub_le _ (u x) _).trans (add_le_add ?_ ih)
    rw [refreshStep_randomWalkKernel M Q a u hm hb]
    let α (z : Point d) := massAcceptance M a x (x+z)
    have hα : Measurable α :=
      measurable_massAcceptance M a measurable_const (measurable_const.add measurable_id)
    have hi : Integrable α Q := by
      refine .of_bound hα.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
      have h := massAcceptance_mem_Icc M a x (x+z)
      rw [Real.norm_eq_abs,abs_of_nonneg h.1]
      exact h.2
    have hp : Integrable (fun z => attemptPayoff M a u (x,z)) Q :=
      .of_bound ((measurable_attemptPayoff M a hm).comp measurable_prodMk_left).aestronglyMeasurable
        1 (ae_of_all _ fun z => abs_attemptPayoff_le M a hb (x,z))
    rw [show u x = ∫ _ : Point d, u x ∂Q by simp,← integral_sub hp (integrable_const _),
      ← integral_const_mul,← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hi.const_mul 2)
    refine ae_of_all _ fun z => ?_
    change ‖α z * u (x+z) + (1-α z) * u x - u x‖ ≤ 2 * α z
    have ha : 0 ≤ α z := (massAcceptance_mem_Icc M a x (x+z)).1
    rw [show α z * u (x+z) + (1-α z) * u x - u x = α z * (u (x+z) - u x) by ring,
      Real.norm_eq_abs,abs_mul,abs_of_nonneg ha,mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ((add_le_add (hb _) (hb _)).trans
      (by norm_num))) ha

theorem floor_walk_tail {m θ : ℝ} (hm : 0 < m) (ht : θ ∈ Ioc (0:ℝ) 1) :
    ∃ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ∀ B : Matrix (Fin d) (Fin d) ℝ,
      m • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B → ((j:ℝ)+1)^n < ‖B‖ →
      ∀ a : ℝ, ∀ f : Point d → ℝ, Measurable f → (∀ x, |f x| ≤ 1) → ∀ x,
      |refreshProduct M (gaussianSchedule M B).moves a f x - f x| ≤
        C * floorWeight M θ x * Real.sqrt (1 / ((j:ℝ)+1)) := by
  obtain ⟨n,hn⟩ := floor_power_mesh ht.1
  let L := (Real.sqrt (2*Real.pi))⁻¹ ^ d / Real.sqrt (m^(d-1))
  have hl : 0 < L := by unfold L; positivity
  refine ⟨n,M.T * (2 * L^θ),by positivity,?_⟩
  intro j B hb hr a f hf hu x
  let R := ((j:ℝ)+1)^n
  have hR : 0 < R := by unfold R; positivity
  have hd := floor_det_lower hm hb hR.le hr
  have hp := posDef_of_scalar_lower hm hb
  let Q := multivariateGaussian 0 B
  have hQ : Q ≤ ENNReal.ofReal (L * (Real.sqrt R)⁻¹) • volume := by
    refine (gaussian_det_ceiling hp).trans ?_
    intro s
    simp only [Measure.smul_apply,smul_eq_mul]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_of_nonneg_left (by positivity)
      (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hd)).trans_eq
    rw [Real.sqrt_mul hR.le]
    unfold L
    ring
  rw [gaussianSchedule_moves]
  refine (replicate_identity M a hf hu M.T x).trans ?_
  have hac := accepted_le_ceiling M (by positivity : 0 < L * (Real.sqrt R)⁻¹) hQ a
    (measurable_const (a := (1:ℝ))) (by intro; simp) x
  simp only [mul_one,integral_const,probReal_univ,one_smul] at hac
  have hx := M.p_pos x
  have h := hac.trans (power_min ⟨ht.1.le,ht.2⟩ (by positivity))
  rw [Real.div_rpow (by positivity) hx.le,Real.mul_rpow hl.le (by positivity)] at h
  have he := h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hn ((j:ℝ)+1) (by simp)) (by positivity : 0 ≤ L^θ)) (by positivity))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg M.T)).trans_eq ?_
  rw [floorWeight,Real.rpow_neg hx.le]
  ring

end ParticleReview
