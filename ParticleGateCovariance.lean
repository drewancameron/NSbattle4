module

public import ParticleGateMatrix
public import ParticleMixL2
import EvidenceLikelihoodVariance
import Mathlib.Probability.Moments.Variance

/-! # Covariance matrices for the physical proposal filter

On empirical and population moments the quadratic form is exactly
I + C/(τ + tr C) with C the two-coordinate covariance. The extension
to arbitrary five-vectors only serves to define a continuous link.
The direction of the move enters through both diagonal terms and the
signed cross term, including on rank-one clouds. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Gate
open Menu Mix.Covariance

variable {τ : ℝ} {m : Fin 5 → ℝ}

def diagX (m : Fin 5 → ℝ) : ℝ := m 2 - m 0 ^ 2

def diagY (m : Fin 5 → ℝ) : ℝ := m 3 - m 1 ^ 2

def clip (a : ℝ) : Mix.Weight :=
  ⟨max 0 (min 1 a), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem continuous_clip : Continuous clip :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

/-- A globally continuous extension of the three normalized matrix entries. -/
def shape (hτ : 0 < τ) (m : Fin 5 → ℝ) : Shape :=
  ![clip (diagX m / denom τ m), clip (diagY m / denom τ m), weight hτ m]

theorem continuous_shape (hτ : 0 < τ) : Continuous (shape hτ) := by
  have hd : Continuous (denom τ) := by unfold denom trace cross; fun_prop
  have hx : Continuous diagX := by unfold diagX; fun_prop
  have hy : Continuous diagY := by unfold diagY; fun_prop
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_clip.comp (hx.div hd fun m => (denom_pos hτ m).ne')
  · exact continuous_clip.comp (hy.div hd fun m => (denom_pos hτ m).ne')
  · exact continuous_weight hτ

def covForm (m : Fin 5 → ℝ) (u v : ℝ) : ℝ :=
  diagX m * u ^ 2 + diagY m * v ^ 2 + 2 * cross m * u * v

/-- Positive semidefiniteness of the covariance represented by five moments. -/
def Valid (m : Fin 5 → ℝ) : Prop := ∀ u v, 0 ≤ covForm m u v

theorem Valid.diag (hm : Valid m) : 0 ≤ diagX m ∧ 0 ≤ diagY m := by
  constructor
  · simpa [covForm] using hm 1 0
  · simpa [covForm] using hm 0 1

theorem Valid.trace_nonneg (hm : Valid m) : 0 ≤ trace m :=
  add_nonneg hm.diag.1 hm.diag.2

theorem Valid.denom_eq (hm : Valid m) (τ : ℝ) : denom τ m = τ + trace m := by
  have h : 2 * |cross m| ≤ trace m := by
    rw [← abs_two (α := ℝ),← abs_mul,abs_le]
    have h₁ := hm 1 1
    have h₂ := hm 1 (-1)
    change _ ∧ _ ≤ diagX m + diagY m
    change -(diagX m + diagY m) ≤ _ ∧ _
    unfold covForm at h₁ h₂
    constructor <;> linarith only [h₁,h₂]
  exact congrArg (τ + ·) (max_eq_left h)

theorem Valid.entries (hm : Valid m) (hτ : 0 < τ) :
    (shape hτ m 0 : ℝ) = diagX m / (τ + trace m) ∧
    (shape hτ m 1 : ℝ) = diagY m / (τ + trace m) ∧
    (shape hτ m 2 : ℝ) - 1/2 = cross m / (τ + trace m) := by
  have hd := add_pos_of_pos_of_nonneg hτ hm.trace_nonneg
  have hc {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ trace m) :
      (clip (a / denom τ m) : ℝ) = a / (τ + trace m) := by
    have hu := (div_le_one hd).mpr (hb.trans (le_add_of_nonneg_left hτ.le))
    simp only [clip,hm.denom_eq τ,min_eq_right hu,max_eq_right (div_nonneg ha hd.le)]
  refine ⟨hc hm.diag.1 (le_add_of_nonneg_right hm.diag.2),
    hc hm.diag.2 (le_add_of_nonneg_left hm.diag.1),?_⟩
  change 1/2 + cross m / denom τ m - 1/2 = _
  rw [hm.denom_eq τ,add_sub_cancel_left]

theorem Valid.form_eq (hm : Valid m) (hτ : 0 < τ) (u v : ℝ) :
    form (shape hτ m) u v = u ^ 2 + v ^ 2 + covForm m u v / (τ + trace m) := by
  obtain ⟨hx,hy,hc⟩ := hm.entries hτ
  rw [form,hx,hy,hc,covForm]
  ring

/-- Uniform ellipticity improves on realized moments. No determinant
condition is needed, even for a single surviving label. -/
theorem Valid.spectral (hm : Valid m) (hτ : 0 < τ) (u v : ℝ) :
    u ^ 2 + v ^ 2 ≤ form (shape hτ m) u v ∧
    form (shape hτ m) u v ≤ 2 * (u ^ 2 + v ^ 2) := by
  have hd := add_pos_of_pos_of_nonneg hτ hm.trace_nonneg
  rw [hm.form_eq hτ]
  refine ⟨le_add_of_nonneg_right (div_nonneg (hm u v) hd.le),?_⟩
  have hor := hm v (-u)
  have hu : covForm m u v ≤ (u ^ 2 + v ^ 2) * trace m := by
    change _ ≤ _ * (diagX m + diagY m)
    unfold covForm at hor ⊢
    linarith only [hor]
  rw [two_mul]
  exact add_le_add_right ((div_le_iff₀ hd).mpr
    (hu.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hτ.le) (by positivity)))) _

theorem Valid.flat (hm : Valid m) (hτ : 0 < τ) (ht : trace m = 0) (u v : ℝ) :
    form (shape hτ m) u v = u ^ 2 + v ^ 2 := by
  have hor := hm v (-u)
  have h : covForm m u v = 0 := by
    refine le_antisymm ?_ (hm u v)
    change diagX m + diagY m = 0 at ht
    unfold covForm at hor ⊢
    linarith only [hor,congrArg (fun t => (u ^ 2 + v ^ 2) * t) ht]
  rw [hm.form_eq hτ,h,zero_div,add_zero]

variable {E : Type*} [MeasurableSpace E] {n : ℕ}

omit [MeasurableSpace E] in
/-- The fit excludes just the label selected by this event's fresh order. -/
theorem valid_physical (z x y : E → ℝ) (X : Label n → E) (o : OrderCode n) :
    Valid (fun i => physicalMean z (features x y i) X o) := by
  intro u v
  let f := fun a => u * x a + v * y a
  have hp : 0 ≤ physicalSpread z f X o := by
    have h := physicalCov_bound z f f X o
    linarith only [h,abs_nonneg (Mix.Covariance.physicalCov z f f X o)]
  change 0 ≤ physicalSpread z x X o * u ^ 2 + physicalSpread z y X o * v ^ 2 +
    2 * Mix.Covariance.physicalCov z x y X o * u * v
  simp only [f,physicalSpread,physicalMean,Mix.Covariance.physicalCov,add_sq,mul_pow,mul_assoc,
    Finset.sum_add_distrib,← Finset.mul_sum,div_eq_mul_inv] at hp ⊢
  simp only [mul_left_comm _ v,← Finset.mul_sum] at hp
  linarith only [hp]

variable {d : ℕ} {M : Model d} {π : Measure E} {z x y : E → ℝ}
  {ι : Type} {K : ι → Fin M.T → Kernel E E} (D : Lift M π z K)

include D in
/-- Population covariance after the same strict rank cut. The two
coordinates can be unbounded, with just a finite second moment. -/
theorem valid_cut [Nonempty ι] (hx : Measurable x) (hy : Measurable y)
    (bx : MemLp x 2 π) (by' : MemLp y 2 π) {s : ℝ} (hs : 0 ≤ s) :
    Valid (fun i => cutMean π z (features x y i) s) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let := trimmedLaw_probability M hs
  have hz : Measurable z := D.rank_eq i ▸ (D.presentation i).measurable_rank
  have hcut {f : E → ℝ} (hf : Measurable f) :
      cutMean π z f s = ∫ t, (f ∘ D.encode) t ∂trimmedLaw M s :=
    ((integral_trimmedLaw M s _).trans (D.fluidLiveMean_eq_cutMean hz hf s)).symm
  have he : MeasurePreserving D.encode M.prior π := ⟨D.measurable_encode,D.map_prior⟩
  have hm {f : E → ℝ} (bf : MemLp f 2 π) : MemLp (f ∘ D.encode) 2 (trimmedLaw M s) :=
    ((bf.comp_measurePreserving he).restrict _).smul_measure ENNReal.ofReal_ne_top
  have h₁ := hm bx
  have h₂ := hm by'
  intro u v
  have h := variance_nonneg (u • (x ∘ D.encode) + v • (y ∘ D.encode)) (trimmedLaw M s)
  rw [variance_add (h₁.const_smul u) (h₂.const_smul v),variance_smul,variance_smul,
    covariance_smul_left,covariance_smul_right,covariance_eq_sub h₁ h₂,
    variance_eq_sub h₁,variance_eq_sub h₂] at h
  change 0 ≤ spreadAt π z x s * u ^ 2 + spreadAt π z y s * v ^ 2 +
    2 * cutCov π z x y s * u * v
  unfold cutCov spreadAt
  rw [hcut (f := fun t => x t * y t) (hx.mul hy),hcut hx,hcut hy,
    hcut (f := fun t => x t ^ 2) (hx.pow_const 2),hcut (f := fun t => y t ^ 2) (hy.pow_const 2)]
  simp only [Pi.pow_apply,Pi.mul_apply,Function.comp_apply] at h ⊢
  linarith only [h]

end ParticleReview.Gate
