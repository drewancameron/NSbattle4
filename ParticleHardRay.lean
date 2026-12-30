module

public import ParticleHardGate
public import ParticleGatePlane

/-! # Diagonal support from a surviving physical seed

In a small square near the origin, a positive segment in the diagonal
direction stays within the curved band. From every seed there, a change
of the diagonal level between two ellipsoids can be detected on an open
set of destinations inside that band. The test set excludes the seed,
so rejected mass cannot obscure the distinction. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Hard
open CurvedRidge

def core : Set (ℝ × ℝ) := Ioo (0:ℝ) (1/16) ×ˢ Ioo (0:ℝ) (1/16)

def rayMove (p : Gate.Shape) : Kernel (ℝ × ℝ) (ℝ × ℝ) :=
  Gate.kernel (Kernel.const _ prior) (ellipsoid.prob p) (ellipsoid.section_measurable p)

instance (p : Gate.Shape) : IsMarkovKernel (rayMove p) := by unfold rayMove; infer_instance

theorem core_mass : prior core = ENNReal.ofReal (1/256) := by
  rw [prior,core,Measure.prod_prod,unitDraw,Measure.restrict_apply measurableSet_Ioo,
    Ioo_inter_Ioo,Real.volume_Ioo]
  norm_num [← ENNReal.ofReal_mul]

private def unitSquare := Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1

private theorem along_ray {a : ℝ × ℝ} (ha : a ∈ core) {t : ℝ} (ht : 0 ≤ t) (hu : t < 3/4) :
    a + (t,t) ∈ unitSquare ∩ band (3/8) := by
  change (0 < a.1 ∧ a.1 < 1/16) ∧ (0 < a.2 ∧ a.2 < 1/16) at ha
  have h : a + (t,t) ∈ unitSquare := by
    change (0 < a.1+t ∧ a.1+t < 1) ∧ (0 < a.2+t ∧ a.2+t < 1)
    constructor <;> constructor <;> linarith only [ht,hu,ha.1.1,ha.1.2,ha.2.1,ha.2.2]
  refine ⟨h,?_⟩
  change |a.2+t - (a.1+t)^2| < 3/8
  have hx : a.1+t ∈ Ioo (0:ℝ) 1 := h.1
  rw [abs_lt]
  constructor
  · linarith only [ha.1.2,ha.2.1,mul_pos hx.1 (sub_pos.mpr hx.2)]
  · linarith only [ha.1.1,ha.2.2,sq_nonneg (a.1+t-1/2)]

theorem core_band : core ⊆ band (3/8) := by
  intro a ha
  have h : a + 0 ∈ band (3/8) := (along_ray ha (le_refl 0) (by norm_num)).2
  rwa [add_zero] at h

private theorem displacement {a b : ℝ × ℝ} (ha : a ∈ core) (hb : b ∈ unitSquare) :
    b-a ∈ box := by
  change (0 < a.1 ∧ a.1 < 1/16) ∧ (0 < a.2 ∧ a.2 < 1/16) at ha
  change (0 < b.1 ∧ b.1 < 1) ∧ (0 < b.2 ∧ b.2 < 1) at hb
  change (-1 ≤ b.1-a.1 ∧ -1 ≤ b.2-a.2) ∧ (b.1-a.1 ≤ 1 ∧ b.2-a.2 ≤ 1)
  constructor <;> constructor <;> linarith only [ha.1.1,ha.1.2,ha.2.1,ha.2.2,
    hb.1.1,hb.1.2,hb.2.1,hb.2.2]

private theorem between_levels {p q : Gate.Shape} (hp : 2 ≤ level p (1,1))
    (hpq : level p (1,1) < level q (1,1)) :
    ∃ t ∈ Ioo (0:ℝ) (3/4), level p (t,t) < 1 ∧ 1 < level q (t,t) := by
  obtain ⟨c,hpc,hcq⟩ := exists_between hpq
  have hc : 1 ∈ Ioo ((0:ℝ)^2 * c) ((3/4)^2 * c) := by
    constructor <;> linarith only [hp,hpc]
  have hf : Continuous fun t : ℝ => t^2 * c := by fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 3/4) hf.continuousOn hc
  have heq (w : Gate.Shape) : level w (t,t) = t^2 * level w (1,1) := by
    simpa using level_smul w t (1,1)
  have ht₂ := pow_pos ht.1 2
  refine ⟨t,ht,?_⟩
  rw [heq,heq]
  exact ⟨(mul_lt_mul_of_pos_left hpc ht₂).trans_eq he,
    he.symm.trans_lt (mul_lt_mul_of_pos_left hcq ht₂)⟩

/-- A fixed open destination set receives its full redraw mass for p
and no mass for q. It lies entirely in the strict physical band. -/
theorem ray_separate {a : ℝ × ℝ} (ha : a ∈ core) {p q : Gate.Shape}
    (hp : 2 ≤ level p (1,1)) (hpq : level p (1,1) < level q (1,1)) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ V ⊆ band (3/8) ∧ a ∉ V ∧ 0 < prior V ∧
      rayMove p a V = prior V ∧ rayMove q a V = 0 := by
  let V := ((unitSquare ∩ band (3/8)) ∩ {b | level p (b-a) < 1}) ∩ {b | 1 < level q (b-a)}
  have ho : IsOpen (band (3/8)) :=
    isOpen_lt (show Continuous fun b : ℝ × ℝ => |b.2 - b.1^2| by fun_prop) continuous_const
  have hc (w : Gate.Shape) : Continuous fun b => level w (b-a) :=
    (continuous_level w).comp (continuous_id.sub continuous_const)
  have hV : IsOpen V :=
    (((isOpen_Ioo.prod isOpen_Ioo).inter ho).inter (isOpen_lt (hc p) continuous_const)).inter
      (isOpen_lt continuous_const (hc q))
  have hn : a ∉ V := by
    intro h
    have he : 1 < level q (a-a) := h.2
    norm_num [level,Gate.form] at he
  obtain ⟨t,ht,h₁,h₂⟩ := between_levels hp hpq
  have hb := along_ray ha ht.1.le ht.2
  have hmem : a + (t,t) ∈ V :=
    ⟨⟨hb,by simpa only [mem_ofPred_eq,add_sub_cancel_left] using h₁⟩,
      by simpa only [mem_ofPred_eq,add_sub_cancel_left] using h₂⟩
  refine ⟨V,hV,fun _ h => h.1.1.2,hn,?_,?_,?_⟩
  · rw [prior,unitDraw,Measure.prod_restrict,← Measure.volume_eq_prod,
      Measure.restrict_apply hV.measurableSet]
    exact (hV.inter (isOpen_Ioo.prod isOpen_Ioo)).measure_pos volume ⟨_,hmem,hb.1⟩
  · rw [rayMove,Gate.kernel_apply_set _ _ _ _ hV.measurableSet,indicator_of_notMem hn,
      add_zero,Kernel.const_apply]
    refine (setLIntegral_congr_fun hV.measurableSet (g := fun _ => 1) ?_).trans
      (by rw [setLIntegral_const,one_mul])
    intro b h
    have hpass : pass p (b-a) := ⟨displacement ha h.1.1.1,h.1.2⟩
    dsimp only
    rw [prob_eq,ite_eq_left hpass,ENNReal.ofReal_one]
  · rw [rayMove,Gate.kernel_apply_set _ _ _ _ hV.measurableSet,indicator_of_notMem hn,
      add_zero,Kernel.const_apply]
    refine (setLIntegral_congr_fun hV.measurableSet (g := fun _ => 0) ?_).trans
      (by rw [setLIntegral_const,zero_mul])
    intro b h
    have hfail : ¬ pass q (b-a) := fun he => h.2.not_gt he.2
    dsimp only
    rw [prob_eq,ite_eq_right hfail,ENNReal.ofReal_zero]

theorem ray_identifies {a : ℝ × ℝ} (ha : a ∈ core) {p q : Gate.Shape}
    (hp : 2 ≤ level p (1,1)) (hq : 2 ≤ level q (1,1))
    (h : ∀ V : Set (ℝ × ℝ), IsOpen V → V ⊆ band (3/8) → a ∉ V →
      (0 < rayMove p a V ↔ 0 < rayMove q a V)) :
    level p (1,1) = level q (1,1) := by
  rcases lt_trichotomy (level p (1,1)) (level q (1,1)) with hlt | he | hgt
  · obtain ⟨V,hV,hs,hn,hpos,he,hz⟩ := ray_separate ha hp hlt
    exact ((h V hV hs hn).mp (hpos.trans_eq he.symm)).ne' hz |>.elim
  · exact he
  · obtain ⟨V,hV,hs,hn,hpos,he,hz⟩ := ray_separate ha hq hgt
    exact ((h V hV hs hn).mpr (hpos.trans_eq he.symm)).ne' hz |>.elim

end ParticleReview.Hard
