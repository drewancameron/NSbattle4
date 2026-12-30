module

public import ParticleLocationTwo

/-! # Support of one and two strict fitted location steps

An open part of the curved band receives positive mass if it contains
an interior point of the square within one admissible displacement.
Conversely, the sum of two actual displacements lies in the open
ellipse of twice the radius, including when one or both trials hold. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Location
open CurvedRidge

variable {p : Gate.Shape} {w : ℝ} {x y : ℝ × ℝ} {V : Set (ℝ × ℝ)}

theorem trial_pos (hw : r (bandTime (3/8)) ≤ w)
    (hV : IsOpen V) (hs : V ⊆ band (3/8)) (hy : y ∈ V)
    (hsq : y ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) (hl : level p (y-x) < 1/4) :
    0 < trial p w x V := by
  let U := V ∩ {b | level p (b-x) < 1/4}
  let B := {b | Hard.ridgeRank b < w}
  have hu : IsOpen U := hV.inter (isOpen_lt
    ((continuous_level p).comp (continuous_id.sub continuous_const)) continuous_const)
  have hz : Measurable Hard.ridgeRank := RandomRank.measurable_scoreRank prior measurable_score
  have hm : MeasurableSet B := measurableSet_lt hz measurable_const
  have hcut : U ∩ B =ᵐ[prior] U := by
    filter_upwards [native_cut (w := 3/8) (by norm_num)] with b hb
    apply propext
    exact ⟨fun h => h.1,fun h => ⟨h,(hb.mpr (hs h.1)).trans_le hw⟩⟩
  have hp : 0 < prior (U ∩ B) := by
    rw [measure_congr hcut,prior,unitDraw,Measure.prod_restrict,← Measure.volume_eq_prod,
      Measure.restrict_apply hu.measurableSet]
    exact (hu.inter (isOpen_Ioo.prod isOpen_Ioo)).measure_pos volume ⟨y,⟨hy,hl⟩,hsq⟩
  have ht : Measurable (fun b => if Hard.ridgeRank b < w then b else x) :=
    Measurable.ite hm measurable_id measurable_const
  rw [trial,Hard.strictLaw,Measure.map_apply ht hV.measurableSet]
  refine lt_of_lt_of_le (b := full.kernel p x (U ∩ B)) ?_ (measure_mono ?_)
  · rw [full.kernel_apply_set p x (hu.measurableSet.inter hm)]
    refine lt_of_lt_of_le ?_ le_self_add
    rw [setLIntegral_pos_iff (full.section_measurable p x).ennreal_ofReal]
    refine hp.trans_le (measure_mono fun b hb => ⟨?_,hb⟩)
    rw [Function.mem_support,← pos_iff_ne_zero,ENNReal.ofReal_pos,full_w,weight,
      ite_eq_left (show b-x ∈ region p from hb.1.2)]
    exact div_pos (mul_pos square_pos (det_pos p)) disc_pos
  · intro b hb
    rw [mem_preimage,ite_eq_left (show Hard.ridgeRank b < w from hb.2)]
    exact hb.1.1

theorem trial_support (p : Gate.Shape) (w : ℝ) (x : ℝ × ℝ) :
    ∀ᵐ y ∂trial p w x, level p (y-x) < 1/4 := by
  let S := {y | ¬ level p (y-x) < 1/4}
  have hm : MeasurableSet S := (measurableSet_lt
    ((continuous_level p).comp (continuous_id.sub continuous_const)).measurable
    measurable_const).compl
  have hx : x ∉ S := by norm_num [S,level,mul]
  rw [ae_iff]
  change trial p w x S = 0
  rw [trial,Hard.strictLaw_apply (RandomRank.measurable_scoreRank prior measurable_score) hm hx]
  refine measure_mono_null inter_subset_left ?_
  rw [full.kernel_apply_set p x hm,indicator_of_notMem hx,add_zero]
  refine (setLIntegral_congr_fun hm (g := fun _ => 0) ?_).trans
    (by rw [setLIntegral_const,zero_mul])
  intro y hy
  dsimp only
  rw [full_w,weight,ite_eq_right (show y-x ∉ region p from hy),ENNReal.ofReal_zero]

theorem level_add_lt {u v : ℝ × ℝ} (hu : level p u < 1/4) (hv : level p v < 1/4) :
    level p (u+v) < 1 := by
  have he : level p (u+v) + level p (u-v) = 2 * (level p u + level p v) := by
    simp only [level,mul,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
    ring
  have hn : 0 ≤ level p (u-v) := add_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith only [hu,hv,he,hn]

theorem twoStep_null (p : Gate.Shape) (w : ℝ) (x : ℝ × ℝ)
    (hV : MeasurableSet V) (hs : ∀ y ∈ V, 1 ≤ level p (y-x)) :
    twoStep p w x V = 0 := by
  have hm : Measurable (fun a => trial p w a V) :=
    (Measure.measurable_coe hV).comp (measurable_trial p w)
  rw [twoStep,Measure.bind_apply hV (measurable_trial p w).aemeasurable,
    lintegral_eq_zero_iff hm]
  filter_upwards [trial_support p w x] with y hy
  refine measure_mono_null ?_ (ae_iff.mp (trial_support p w y))
  intro z hz h
  have he := level_add_lt h hy
  rw [sub_add_sub_cancel] at he
  exact (hs z hz).not_gt he

/-- A single path through interior points gives a positive two-step
probability for an open set. Nearby midpoints also permit the second move. -/
theorem twoStep_pos (hw : r (bandTime (3/8)) ≤ w)
    (hV : IsOpen V) (hs : V ⊆ band (3/8)) {z : ℝ × ℝ} (hz : z ∈ V)
    (hsq : z ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1)
    (hy : y ∈ (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) ∩ band (3/8))
    (h₁ : level p (y-x) < 1/4) (h₂ : level p (z-y) < 1/4) :
    0 < twoStep p w x V := by
  let U := band (3/8) ∩ {b | level p (z-b) < 1/4}
  have ho : IsOpen (band (3/8)) :=
    isOpen_lt (show Continuous fun b : ℝ × ℝ => |b.2 - b.1^2| by fun_prop) continuous_const
  have hU : IsOpen U := ho.inter (isOpen_lt
    ((continuous_level p).comp (continuous_const.sub continuous_id)) continuous_const)
  have hp := trial_pos hw hU inter_subset_left (show y ∈ U from ⟨hy.2,h₂⟩) hy.1 h₁
  have hm : Measurable (fun a => trial p w a V) :=
    (Measure.measurable_coe hV.measurableSet).comp (measurable_trial p w)
  rw [twoStep,Measure.bind_apply hV.measurableSet (measurable_trial p w).aemeasurable,
    ← setLIntegral_univ,setLIntegral_pos_iff hm,inter_univ]
  refine hp.trans_le (measure_mono fun b hb => ?_)
  exact (trial_pos (x := b) (p := p) hw hV hs hz hsq hb.2).ne'

end ParticleReview.Location
