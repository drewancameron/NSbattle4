module

public import ParticleLocationMatrix
public import ParticleHardPair
public import ParticleGateRaw
public import ParticleGateInference

/-! # Covariance axes of the fitted location matrix

The matrix B acts by the identity plus the normalized empirical
covariance. Scaling B by the reciprocal determinant preserves the order
of the covariance eigenvalues. For two survivors, this scaled map fixes
their difference and contracts the perpendicular direction when they
are distinct. These statements concern the proposed displacement before
any boundary or likelihood rejection. -/

@[expose] public section
noncomputable section
open NestedSampling
namespace ParticleReview.Location
open Gate Mix.Covariance

variable {τ : ℝ} {m : Fin 5 → ℝ}

def covMul (m : Fin 5 → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (diagX m * z.1 + cross m * z.2, cross m * z.1 + diagY m * z.2)

private theorem mul_of_entries {p : Shape} {d : ℝ}
    (h : (p 0 : ℝ) = diagX m / d ∧ (p 1 : ℝ) = diagY m / d ∧
      (p 2 : ℝ) - 1/2 = cross m / d) (z : ℝ × ℝ) :
    mul p z = z + d⁻¹ • covMul m z := by
  obtain ⟨hx,hy,hc⟩ := h
  ext <;> simp only [mul,a,b,c,covMul,hx,hy,hc,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem mul_shape (hm : Valid m) (hτ : 0 < τ) (z : ℝ × ℝ) :
    mul (shape hτ m) z = z + (τ + trace m)⁻¹ • covMul m z :=
  mul_of_entries (hm.entries hτ) z

theorem mul_matrixFit {E : Type*} [MeasurableSpace E] {z x y : E → ℝ}
    (hz : Measurable z) (hx : Measurable x) (hy : Measurable y)
    (hτ : 0 < τ) (n k : ℕ) (X : Label n → E) (o : OrderCode n) (v : ℝ × ℝ) :
    let m := fun i => Menu.physicalMean z (features x y i) X o
    mul ((matrixFit z hz hx hy hτ).c n k X o) v = v + (τ + trace m)⁻¹ • covMul m v :=
  mul_shape (valid_physical z x y X o) hτ v

theorem mul_rawShape (hm : Valid m) (z : ℝ × ℝ) :
    mul (rawShape m) z = z + (trace m)⁻¹ • covMul m z :=
  mul_of_entries hm.raw_entries z

theorem mul_rawShape_zero (ht : trace m = 0) (z : ℝ × ℝ) : mul (rawShape m) z = z := by
  rw [rawShape_zero ht]
  change ((1 + (0:ℝ))*z.1 + (1/2 - 1/2)*z.2, (1/2 - 1/2)*z.1 + (1 + 0)*z.2) = z
  simp

theorem scaled_mul_shape_eigen (hm : Valid m) (hτ : 0 < τ) {v : ℝ × ℝ} {t : ℝ}
    (hv : covMul m v = t • v) :
    let p := shape hτ m
    (det p)⁻¹ • mul p v = ((1 + t / (τ + trace m)) / det p) • v := by
  dsimp only
  simp only [mul_shape hm hτ,hv,div_eq_inv_mul,mul_smul,add_smul,one_smul]

theorem scaled_eigen_strictMono (hm : Valid m) (hτ : 0 < τ) :
    StrictMono fun t : ℝ => (1 + t / (τ + trace m)) / det (shape hτ m) := by
  intro s t hst
  exact div_lt_div_of_pos_right (add_lt_add_right
    (div_lt_div_of_pos_right hst (add_pos_of_pos_of_nonneg hτ hm.trace_nonneg)) _) (det_pos _)

private theorem pair_axes_of_entries (x y : ℝ × ℝ) {p : Shape} {d : ℝ}
    (h : (p 0 : ℝ) = diagX (Hard.pair x y) / d ∧
      (p 1 : ℝ) = diagY (Hard.pair x y) / d ∧
      (p 2 : ℝ) - 1/2 = cross (Hard.pair x y) / d) :
    let v := x - y
    let w := (-v.2,v.1)
    let k := 1 + trace (Hard.pair x y) / d
    det p = k ∧ mul p v = k • v ∧ mul p w = w := by
  obtain ⟨hx,hy,hc⟩ := h
  have h₁ : diagX (Hard.pair x y) = (x.1-y.1)^2 / 4 := by
    norm_num [diagX,Hard.pair,features]
    ring
  have h₂ : diagY (Hard.pair x y) = (x.2-y.2)^2 / 4 := by
    norm_num [diagY,Hard.pair,features]
    ring
  have h₃ : cross (Hard.pair x y) = (x.1-y.1)*(x.2-y.2) / 4 := by
    norm_num [cross,Hard.pair,features]
    ring
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simp only [det,a,b,c,hx,hy,hc,h₁,h₂,h₃,Hard.pair_trace]
    ring
  · ext <;> simp only [mul,a,b,c,hx,hy,hc,h₁,h₂,h₃,Hard.pair_trace,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  · ext <;> simp only [mul,a,b,c,hx,hy,hc,h₁,h₂,h₃,Prod.fst_sub,Prod.snd_sub] <;> ring

/-- The shape of two equally weighted survivors has an explicit determinant
and orthogonal axes, also when the two survivors coincide. -/
theorem pair_axes (x y : ℝ × ℝ) (hτ : 0 < τ) :
    let p := shape hτ (Hard.pair x y)
    let v := x - y
    let w := (-v.2,v.1)
    let s := v.1^2 + v.2^2
    let k := 1 + s / (4*τ + s)
    det p = k ∧ mul p v = k • v ∧ mul p w = w := by
  have h := pair_axes_of_entries x y ((Hard.pair_valid x y).entries hτ)
  dsimp only at h
  rw [Hard.pair_trace,show τ + ((x.1-y.1)^2 + (x.2-y.2)^2) / 4 =
      (4*τ + ((x.1-y.1)^2 + (x.2-y.2)^2)) / 4 by ring,
    div_div_div_cancel_right₀ (by norm_num : (4:ℝ) ≠ 0)] at h
  exact h

theorem pair_scaled_axes (x y : ℝ × ℝ) (hτ : 0 < τ) :
    let p := shape hτ (Hard.pair x y)
    let v := x - y
    let w := (-v.2,v.1)
    let s := v.1^2 + v.2^2
    let k := 1 + s / (4*τ + s)
    (det p)⁻¹ • mul p v = v ∧ (det p)⁻¹ • mul p w = k⁻¹ • w := by
  obtain ⟨hd,hv,hw⟩ := pair_axes x y hτ
  dsimp only
  constructor
  · rw [hv,← hd,inv_smul_smul₀ (det_pos _).ne']
  · rw [hw,hd]

private theorem pair_trace_pos {x y : ℝ × ℝ} (hxy : x ≠ y) : 0 < trace (Hard.pair x y) := by
  rw [Hard.pair_trace]
  refine div_pos ?_ (by norm_num)
  by_cases hx : x.1 = y.1
  · have hy : x.2 ≠ y.2 := fun he => hxy (Prod.ext hx he)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hy))
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) (sq_nonneg _)

theorem pair_det_gt_one {x y : ℝ × ℝ} (hτ : 0 < τ) (hxy : x ≠ y) :
    1 < det (shape hτ (Hard.pair x y)) := by
  have ht := pair_trace_pos hxy
  rw [(pair_axes_of_entries x y ((Hard.pair_valid x y).entries hτ)).1]
  exact lt_add_of_pos_right _ (div_pos ht (add_pos hτ ht))

theorem raw_pair_axes {x y : ℝ × ℝ} (hxy : x ≠ y) :
    let p := rawShape (Hard.pair x y)
    let v := x - y
    let w := (-v.2,v.1)
    det p = 2 ∧ mul p v = (2:ℝ) • v ∧ mul p w = w := by
  have h := pair_axes_of_entries x y (Hard.pair_valid x y).raw_entries
  simpa only [div_self (pair_trace_pos hxy).ne',one_add_one_eq_two] using h

end ParticleReview.Location
