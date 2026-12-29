module

public import ParticleAdaptiveScale
import all ParticleAdaptiveDensity
import all KernelInvariance
import all ParticleScaleMinorization
public import RefreshRegularity

/-! # Test bounds for Gaussian walks with only a covariance floor

The power of the reciprocal prior density need not be bounded. All
kernel actions below are on bounded tests, including tests dominated
by this weight. No restriction on the seed or the cut is needed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Set
open scoped MatrixOrder
namespace ParticleReview
variable {d : ℕ} (M : Model d)

def InGaussianFloor (S : AdaptiveRule M) (m : ℝ) : Prop :=
  ∀ {n k : ℕ} (X : Label n → Point d) (o : OrderCode n),
    ∃ B : Matrix (Fin d) (Fin d) ℝ, m • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B ∧
      S.select n k X o = gaussianSchedule M B

def floorWeight (θ : ℝ) (x : Point d) := (M.p x) ^ (-θ)

theorem floorWeight_pos (θ : ℝ) (x : Point d) : 0 < floorWeight M θ x :=
  Real.rpow_pos_of_pos (M.p_pos x) _

theorem measurable_floorWeight (θ : ℝ) : Measurable (floorWeight M θ) :=
  M.p_smooth.continuous.measurable.pow_const _

private theorem power_min {θ t : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) :
    min 1 t ≤ t ^ θ := by
  rcases le_total t 1 with h | h
  · rw [min_eq_right h]
    simpa using Real.rpow_le_rpow_of_exponent_ge' ht h hθ.1 hθ.2
  · rw [min_eq_left h]
    exact Real.one_le_rpow h hθ.1

private theorem accept_le (a : ℝ) (x y : Point d) :
    massAcceptance M a x y ≤ min 1 (M.p y / M.p x) := by
  unfold massAcceptance
  split
  · exact le_rfl
  · exact le_min zero_le_one (div_nonneg (M.p_pos y).le (M.p_pos x).le)

private theorem accept_weight {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (a : ℝ) (x y : Point d) :
    massAcceptance M a x y * floorWeight M θ y ≤ floorWeight M θ x := by
  apply (mul_le_mul_of_nonneg_right ((accept_le M a x y).trans
    (power_min hθ (div_nonneg (M.p_pos y).le (M.p_pos x).le))) (floorWeight_pos M θ y).le).trans
  rw [floorWeight,floorWeight,Real.div_rpow (M.p_pos y).le (M.p_pos x).le,
    Real.rpow_neg (M.p_pos y).le,Real.rpow_neg (M.p_pos x).le,div_eq_mul_inv,
    mul_right_comm,mul_inv_cancel₀ (Real.rpow_pos_of_pos (M.p_pos y) θ).ne',one_mul]


theorem gaussian_det_ceiling {B : Matrix (Fin d) (Fin d) ℝ} (hb : B.PosDef) :
    multivariateGaussian 0 B ≤ ENNReal.ofReal
      ((Real.sqrt (2*Real.pi))⁻¹ ^ d / Real.sqrt B.det) • volume := by
  let L := (Real.sqrt (2*Real.pi))⁻¹ ^ d
  have hl : 0 < L := by unfold L; positivity
  have hp := Real.sqrt_pos.mpr hb.det_pos
  apply Measure.le_iff.mpr
  intro s hs
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
  change (ENNReal.ofReal (Real.sqrt B.det) • multivariateGaussian 0 B) s ≤ _
  rw [scaled_gaussian_density hb,withDensity_apply _ hs,
    Measure.smul_apply,smul_eq_mul,← mul_assoc,← ENNReal.ofReal_mul hp.le,mul_div_cancel₀ _ hp.ne',
    ← setLIntegral_const]
  apply setLIntegral_mono' hs
  intro v _
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_of_le_one_right hl.le
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (hb.inv.posSemidef.dotProduct_mulVec_nonneg _)) (by norm_num))

theorem floor_ceiling {m : ℝ} (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : Matrix (Fin d) (Fin d) ℝ,
      m • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B →
      multivariateGaussian 0 B ≤ ENNReal.ofReal C • volume := by
  let A := m • (1 : Matrix (Fin d) (Fin d) ℝ)
  have ha : A.PosDef := Matrix.PosDef.one.smul hm
  let L := (Real.sqrt (2*Real.pi))⁻¹ ^ d
  have hl : 0 < L := by unfold L; positivity
  refine ⟨L / Real.sqrt A.det,div_pos hl (Real.sqrt_pos.mpr ha.det_pos),?_⟩
  intro B hB
  have hb := posDef_of_scalar_lower hm hB
  apply (gaussian_det_ceiling hb).trans
  intro s
  simp only [Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_left hl.le (Real.sqrt_pos.mpr ha.det_pos)
      (gaussian_sqrt_det_mono ha hb hB))) _

theorem accepted_le_ceiling {Q : Measure (Point d)} [IsProbabilityMeasure Q]
    {C : ℝ} (hC : 0 < C) (hQ : Q ≤ ENNReal.ofReal C • volume)
    (a : ℝ) {f : Point d → ℝ} (hf : Measurable f) (hu : ∀ y, f y ∈ Icc (0:ℝ) 1)
    (x : Point d) :
    (∫ z, massAcceptance M a x (x+z) * f (x+z) ∂Q) ≤
      min 1 (C * (∫ y, f y ∂M.prior) / M.p x) := by
  let g z := massAcceptance M a x (x+z) * f (x+z)
  have gm : Measurable g :=
    (measurable_massAcceptance M a measurable_const (measurable_const.add measurable_id)).mul
      (hf.comp (measurable_const.add measurable_id))
  have gn (z) : 0 ≤ g z :=
    mul_nonneg (massAcceptance_mem_Icc M a _ _).1 (hu _).1
  have gu (z) : g z ≤ 1 :=
    (mul_le_of_le_one_left (hu _).1 (massAcceptance_mem_Icc M a _ _).2).trans (hu _).2
  have gi : Integrable g Q := .of_bound gm.aestronglyMeasurable 1 (ae_of_all _ fun z =>
    by rw [Real.norm_eq_abs,abs_of_nonneg (gn z)]; exact gu z)
  apply le_min
  · simpa using integral_mono gi (integrable_const (1:ℝ)) gu
  let v z := M.p (x+z) * f (x+z) / M.p x
  have vi : Integrable v volume := by
    apply Integrable.div_const
    apply (measurePreserving_add_left volume x).integrable_comp_of_integrable (g := fun y => M.p y * f y)
    apply M.integrable_priorDensity.mono' (M.p_smooth.continuous.measurable.mul hf).aestronglyMeasurable
    exact ae_of_all _ fun y => by
      rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (M.p_pos y).le (hu y).1)]
      exact mul_le_of_le_one_right (M.p_pos y).le (hu y).2
  have vn (z) : 0 ≤ v z := div_nonneg (mul_nonneg (M.p_pos _).le (hu _).1) (M.p_pos _).le
  have vs := vi.smul_measure (ENNReal.ofReal_ne_top (r := C))
  calc
    _ ≤ ∫ z, v z ∂Q := integral_mono gi (vs.mono_measure hQ) fun z => by
      unfold v
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right ((accept_le M a _ _).trans (min_le_right ..)) (hu _).1
    _ ≤ ∫ z, v z ∂(ENNReal.ofReal C • volume) :=
      integral_mono_measure hQ (ae_of_all _ vn) vs
    _ = _ := by
      unfold v
      rw [integral_smul_measure,ENNReal.toReal_ofReal hC.le,smul_eq_mul,integral_div,
        translated_prior M x f,mul_div_assoc]

private theorem floor_iterate {Q : Measure (Point d)} [IsProbabilityMeasure Q]
    {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (a : ℝ) {f g : Point d → ℝ}
    (hf : Measurable f) (hu : ∀ y, f y ∈ Icc (0:ℝ) 1)
    {L : ℝ} (hg : Measurable g) (hl : ∀ y, |g y| ≤ L)
    {b D : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ D)
    (hbase : ∀ x, (∫ z, massAcceptance M a x (x+z) * f (x+z) ∂Q) ≤ b * floorWeight M θ x)
    (hstart : ∀ x, g x ≤ f x + D * floorWeight M θ x) (k : ℕ) (x : Point d) :
    refreshProduct M (List.replicate k (randomWalkKernel M Q)) a g x ≤
      f x + (2^k * D + (2^k-1)*b) * floorWeight M θ x := by
  induction k generalizing x with
  | zero => simpa [refreshProduct] using hstart x
  | succ k ih =>
    let R := randomWalkKernel M Q
    let Rs := List.replicate k R
    let u := refreshProduct M Rs a g
    let W := floorWeight M θ
    let e := (2:ℝ)^k * D + (2^k-1)*b
    have he : 0 ≤ e := add_nonneg (by positivity)
      (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) hb)
    have hr : ∀ T ∈ Rs, IsMarkovKernel T := by
      intro T ht
      rw [(List.mem_replicate.mp ht).2]
      unfold R
      infer_instance
    have hm : Measurable u := measurable_refreshProduct M Rs hr a hg
    have hu' : ∀ y, |u y| ≤ L := abs_refreshProduct_le M Rs hr a hl
    rw [List.replicate_succ]
    change refreshStep M (randomWalkKernel M Q) a u x ≤ _
    rw [refreshStep_randomWalkKernel M Q a u hm hu']
    let v z := massAcceptance M a x (x+z) * f (x+z)
    have vi : Integrable v Q := by
      have vm : Measurable v :=
        (measurable_massAcceptance M a measurable_const (measurable_const.add measurable_id)).mul
          (hf.comp (measurable_const.add measurable_id))
      apply Integrable.of_bound vm.aestronglyMeasurable 1
      refine ae_of_all _ fun z => ?_
      have ht := massAcceptance_mem_Icc M a x (x+z)
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ht.1 (hu _).1)]
      exact (mul_le_of_le_one_left (hu _).1 ht.2).trans (hu _).2
    have ui : Integrable (fun z => attemptPayoff M a u (x,z)) Q :=
      .of_bound ((measurable_attemptPayoff M a hm).comp measurable_prodMk_left).aestronglyMeasurable
        L (ae_of_all _ fun z => abs_attemptPayoff_le M a hu' (x,z))
    calc
      _ ≤ ∫ z, v z + (f x + 2 * e * W x) ∂Q := by
        apply integral_mono ui (vi.add (integrable_const _))
        intro z
        let y := x+z
        let t := massAcceptance M a x y
        obtain ⟨ht,ht'⟩ := massAcceptance_mem_Icc M a x y
        change t * u y + (1-t) * u x ≤ t * f y + _
        have hy : u y ≤ f y + e * W y := ih y
        have hx : u x ≤ f x + e * W x := ih x
        have h1 : t * W y ≤ W x := accept_weight M hθ a x y
        have h2 := mul_le_mul_of_nonneg_left hy ht
        have h3 := (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht')).trans
          (mul_le_of_le_one_left (add_nonneg (hu x).1 (mul_nonneg he (floorWeight_pos M θ x).le))
            (sub_le_self _ ht))
        linarith only [h2,h3,mul_le_mul_of_nonneg_left h1 he]
      _ ≤ _ := by
        rw [integral_add vi (integrable_const _),integral_const,probReal_univ,one_smul]
        apply (add_le_add_left (hbase x) _).trans
        unfold W e
        rw [pow_succ]
        exact le_of_eq (by ring)

theorem floorProduct_weight {Q : Measure (Point d)} [IsProbabilityMeasure Q]
    {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (k : ℕ) (a : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) {L : ℝ} (hl : ∀ y, |f y| ≤ L)
    (hu : ∀ y, f y ≤ floorWeight M θ y) (x : Point d) :
    refreshProduct M (List.replicate k (randomWalkKernel M Q)) a f x ≤
      2^k * floorWeight M θ x := by
  simpa using floor_iterate M (Q := Q) hθ a (f := fun _ => 0) measurable_const
    (fun _ => ⟨le_rfl,zero_le_one⟩) hf hl (b := 0) le_rfl zero_le_one
    (by simp) (by simpa using hu) k x

theorem floorProduct_le {m θ : ℝ} (hm : 0 < m) (hθ : θ ∈ Icc (0:ℝ) 1) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (B : Matrix (Fin d) (Fin d) ℝ),
      m • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B → ∀ (a : ℝ) (f : Point d → ℝ),
      Measurable f → (∀ x, f x ∈ Icc (0:ℝ) 1) → ∀ x,
      refreshProduct M (List.replicate k (randomWalkKernel M (multivariateGaussian 0 B))) a f x ≤
        f x + D * (∫ y, f y ∂M.prior)^θ * floorWeight M θ x := by
  obtain ⟨C,hC,h⟩ := floor_ceiling (d := d) hm
  refine ⟨2^k * C^θ,by positivity,?_⟩
  intro B hB a f hf hu x
  let P := ∫ y, f y ∂M.prior
  have hp : 0 ≤ P := integral_nonneg fun y => (hu y).1
  have hl (y) : |f y| ≤ 1 := by rw [abs_of_nonneg (hu _).1]; exact (hu _).2
  have hb (y) : (∫ z, massAcceptance M a y (y+z) * f (y+z) ∂multivariateGaussian 0 B) ≤
      (C^θ * P^θ) * floorWeight M θ y := by
    apply (accepted_le_ceiling M hC (h B hB) a hf hu y).trans
    apply (power_min hθ (div_nonneg (mul_nonneg hC.le hp) (M.p_pos y).le)).trans
    rw [Real.div_rpow (mul_nonneg hC.le hp) (M.p_pos y).le,Real.mul_rpow hC.le hp,
      floorWeight,Real.rpow_neg (M.p_pos y).le,div_eq_mul_inv]
  apply (floor_iterate M hθ a hf hu hf hl (by positivity : 0 ≤ C^θ * P^θ) (D := 0)
    le_rfl hb (by simp) k x).trans
  rw [mul_zero,zero_add,mul_assoc ((2:ℝ)^k) (C^θ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity))
      (floorWeight_pos M θ x).le)

end ParticleReview
