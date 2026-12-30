module

public import ParticleLocationPhysical
public import ParticleLocationVariation

/-! # The normalized location kernel can exceed the prior away from the seed

Every valid fit, including the identity, admits a rectangle of prior mass
1/64 on which the jump density is at least 64/63. The rectangle depends
only on the seed. Its exclusion of the seed separates this obstruction
from the atom of the holding law. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
open scoped Classical
namespace ParticleReview.Location
open Gate CurvedRidge

theorem det_ge_one {p : Shape} (hp : ∀ u v, u^2 + v^2 ≤ form p u v) : 1 ≤ det p := by
  have h₁ := hp 1 1
  have h₂ := hp 1 (-1)
  unfold form at h₁ h₂
  have h : |c p| ≤ ((p 0 : ℝ) + (p 1 : ℝ))/2 := by
    rw [c,abs_le]
    constructor <;> linarith only [h₁,h₂]
  have hsq := mul_le_mul_of_nonneg_left (c_bound p) (abs_nonneg (c p))
  rw [← sq,sq_abs] at hsq
  unfold det a b
  linarith only [h,hsq,mul_nonneg (p 0).2.1 (p 1).2.1,abs_nonneg (c p)]

theorem det_shape {m : Fin 5 → ℝ} (hm : Valid m) {τ : ℝ} (hτ : 0 < τ) :
    1 ≤ det (shape hτ m) :=
  det_ge_one fun u v => (hm.spectral hτ u v).1

theorem det_rawShape {m : Fin 5 → ℝ} (hm : Valid m) : 1 ≤ det (rawShape m) :=
  det_ge_one fun u v => (hm.raw_spectral u v).1

/-- Remove one corner from the bounding square of the disc. -/
theorem disc_le : volume.real disc ≤ 63/64 := by
  let B := Icc (-(1/2):ℝ) (1/2) ×ˢ Icc (-(1/2):ℝ) (1/2)
  let C := Ioo (3/8:ℝ) (1/2) ×ˢ Ioo (3/8:ℝ) (1/2)
  have hB : volume B ≠ ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hCB : C ⊆ B := by
    intro x hx
    exact ⟨⟨le_trans (by norm_num) hx.1.1.le,hx.1.2.le⟩,
      ⟨le_trans (by norm_num) hx.2.1.le,hx.2.2.le⟩⟩
  have hs : disc ⊆ B \ C := by
    intro x hx
    change x.1 ^ 2 + x.2 ^ 2 < 1/4 at hx
    constructor
    · change (-(1/2) ≤ x.1 ∧ x.1 ≤ 1/2) ∧ (-(1/2) ≤ x.2 ∧ x.2 ≤ 1/2)
      constructor <;> constructor <;> linarith only [hx,sq_nonneg x.1,sq_nonneg x.2,
        sq_nonneg (x.1 - 1/2),sq_nonneg (x.1 + 1/2),
        sq_nonneg (x.2 - 1/2),sq_nonneg (x.2 + 1/2)]
    · intro hc
      have hp : (0:ℝ) ≤ 3/8 := by norm_num
      linarith only [hx,pow_le_pow_left₀ hp hc.1.1.le 2,pow_le_pow_left₀ hp hc.2.1.le 2]
  refine (measureReal_mono hs (measure_ne_top_of_subset sdiff_subset hB)).trans_eq ?_
  rw [measureReal_sdiff hCB (measurableSet_Ioo.prod measurableSet_Ioo) hB]
  simp only [B,C,Measure.real,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,
    Real.volume_Ioo,ENNReal.toReal_mul]
  norm_num

/-- One common neighborhood of zero lies inside all the ellipses. -/
theorem mem_region_small (p : Shape) {x : ℝ × ℝ} (hx : |x.1| ≤ 1/8) (hy : |x.2| ≤ 1/8) :
    x ∈ region p := by
  have h {s t : ℝ} (hs : 1 ≤ s ∧ s ≤ 2) (ht : |t| ≤ 1/8) : |s*t| ≤ 2*(1/8) := by
    rw [abs_mul,abs_of_nonneg (zero_le_one.trans hs.1)]
    exact mul_le_mul hs.2 ht (abs_nonneg _) zero_le_two
  have hc {t : ℝ} (ht : |t| ≤ 1/8) : |c p*t| ≤ (1/2)*(1/8) := by
    rw [abs_mul]
    exact mul_le_mul (c_bound p) ht (abs_nonneg _) (by norm_num)
  have h₁ := (abs_add_le _ _).trans (add_le_add (h (a_bounds p) hx) (hc hy))
  have h₂ := (abs_add_le _ _).trans (add_le_add (hc hx) (h (b_bounds p) hy))
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₃ h₄
  change level p x < 1/4
  simp only [level,mul]
  linarith only [h₃,h₄]

private theorem interval {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ a : ℝ, x ∉ Ioo a (a + 1/8) ∧
      ∀ y ∈ Ioo a (a + 1/8), y ∈ Ioo (0:ℝ) 1 ∧ |y-x| ≤ 1/8 := by
  by_cases h : x ≤ 1/2
  · refine ⟨x,fun hx => (lt_irrefl _) hx.1,?_⟩
    intro y hy
    rw [mem_Ioo,abs_le]
    constructor <;> constructor <;> linarith only [hx.1,h,hy.1,hy.2]
  · refine ⟨x - 1/8,fun hx => ?_,?_⟩
    · linarith only [hx.2]
    intro y hy
    rw [mem_Ioo,abs_le]
    constructor <;> constructor <;> linarith only [hx.2,h,hy.1,hy.2]

theorem jump_rectangle {x : ℝ × ℝ} (hx : x ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ x ∉ V ∧ prior.real V = 1/64 ∧
      ∀ p : Shape, ∀ y ∈ V, y-x ∈ region p := by
  obtain ⟨a,ha,hu⟩ := interval hx.1
  obtain ⟨b,_,hv⟩ := interval hx.2
  let V := Ioo a (a + 1/8) ×ˢ Ioo b (b + 1/8)
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
  have hs : V ⊆ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 :=
    fun _ h => ⟨(hu _ h.1).1,(hv _ h.2).1⟩
  refine ⟨V,hV,fun h => ha h.1,?_,fun p _ h =>
    mem_region_small p (hu _ h.1).2 (hv _ h.2).2⟩
  rw [Measure.real,prior,unitDraw,Measure.prod_restrict,← Measure.volume_eq_prod,
    Measure.restrict_apply hV.measurableSet,inter_eq_self_of_subset_left hs,
    Measure.volume_eq_prod,Measure.prod_prod,ENNReal.toReal_mul,Real.volume_Ioo,Real.volume_Ioo]
  norm_num

theorem full_mass : 0 < prior.real univ := by simp

theorem density_obstruction {x : ℝ × ℝ} (hx : x ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :
    letI := restricted_probability full_mass
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ MeasurableSet V ∧ x ∉ V ∧ prior.real V = 1/64 ∧
      ∀ p : Shape, 1 ≤ det p →
        (∀ y ∈ V, 64/63 ≤ weight univ p x y) ∧
        prior V < (ellipse MeasurableSet.univ full_mass).kernel p x V := by
  let := restricted_probability full_mass
  let F := ellipse MeasurableSet.univ full_mass
  obtain ⟨V,hV,hxV,hπ,hr⟩ := jump_rectangle hx
  refine ⟨V,hV,hV.measurableSet,hxV,hπ,?_⟩
  intro p hp
  have hk : (64:ℝ)/63 ≤ det p / volume.real disc := by
    rw [le_div_iff₀ disc_pos]
    linarith only [hp,disc_le]
  have hw : EqOn (weight univ p x) (fun _ => det p / volume.real disc) V := by
    intro y hy
    simp only [weight,ite_eq_left (hr p y hy),probReal_univ,one_mul]
  refine ⟨fun _ h => hk.trans_eq (hw h).symm,?_⟩
  change prior V < F.kernel p x V
  rw [F.kernel_apply_set p x hV.measurableSet,indicator_of_notMem hxV,add_zero,
    ← ofReal_integral_eq_lintegral_ofReal (F.integrable p x).integrableOn
      (ae_of_all _ (F.nonneg p x)),show F.w = weight univ from rfl,
    setIntegral_congr_fun hV.measurableSet hw,setIntegral_const,smul_eq_mul,
    restricted,cond_univ,hπ]
  have ht : (1:ℝ)/64 < 1/64 * (det p / volume.real disc) := by linarith only [hk]
  exact (ofReal_measureReal (μ := prior) (s := V)).symm.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (lt_trans (by norm_num) ht)).mpr (hπ.trans_lt ht))

end ParticleReview.Location
