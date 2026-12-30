module

public import RankHeavyTail
public import ParticleRandomRankAtomless

/-! # Opposite uniform ranks on a product with a Lomax coordinate

The auxiliary factor may have any probability law. Clipping the first
coordinate at zero extends both scores to every point, including the
points outside the support where the scores attain their endpoints.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
open NestedSampling.RankPresentation
namespace ParticleReview.Intrinsic

def radial : Measure ℝ := HeavyTail.prior.map Subtype.val

instance : IsProbabilityMeasure radial :=
  (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance

variable {Y : Type*}

def position (p : ℝ × Y) : ℝ := max 0 p.1

def down (p : ℝ × Y) : ℝ := 1 / (1 + position p)

def up (p : ℝ × Y) : ℝ := 1 - down p

theorem down_mem (p : ℝ × Y) : down p ∈ Ioc (0:ℝ) 1 := by
  have h : 0 ≤ position p := le_max_left _ _
  exact ⟨by unfold down; positivity, (div_le_one (by positivity : 0 < 1 + position p)).mpr
    (le_add_of_nonneg_right h)⟩

theorem up_mem (p : ℝ × Y) : up p ∈ Ico (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (down_mem p).2,sub_lt_self _ (down_mem p).1⟩

variable [MeasurableSpace Y]

abbrev prior (ν : Measure Y) := radial.prod ν

theorem measurable_position : Measurable (position (Y := Y)) :=
  measurable_const.max measurable_fst

theorem measurable_down : Measurable (down (Y := Y)) :=
  measurable_const.div (measurable_const.add measurable_position)

theorem measurable_up : Measurable (up (Y := Y)) := measurable_const.sub measurable_down

variable (ν : Measure Y) [IsProbabilityMeasure ν]

theorem up_map : (prior ν).map up = unitDraw := by
  let g := fun x : ℝ => 1 - 1 / (1 + max 0 x)
  have hg : Measurable g := measurable_const.sub (measurable_const.div
    (measurable_const.add (measurable_const.max measurable_id)))
  change (radial.prod ν).map (g ∘ Prod.fst) = _
  rw [← Measure.map_map hg measurable_fst,measurePreserving_fst.map_eq,radial,
    Measure.map_map hg measurable_subtype_coe,HeavyTail.prior,
    Measure.map_map (hg.comp measurable_subtype_coe) HeavyTail.measurable_quantile]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
  have hh : 0 ≤ (HeavyTail.quantile a : ℝ) := (HeavyTail.quantile a).2
  simp only [Function.comp_apply,g,max_eq_right hh,id_eq]
  change 1 - HeavyTail.likelihood (HeavyTail.quantile a) = a
  rw [HeavyTail.likelihood_quantile (Ioo_subset_Ico_self ha),sub_sub_cancel]

omit [IsProbabilityMeasure ν] in
private theorem uniform_rank {f : ℝ × Y → ℝ} (hf : Measurable f)
    (hm : (prior ν).map f = unitDraw) (p : ℝ × Y) (hp : f p ∈ Icc (0:ℝ) 1) :
    RandomRank.scoreRank (prior ν) f p = 1 - f p := by
  change (prior ν).real (f ⁻¹' Ioi (f p)) = _
  rw [← map_measureReal_apply hf measurableSet_Ioi,hm,← compl_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic,RandomRank.unit_mass_Iic hp]

theorem up_rank : RandomRank.scoreRank (prior ν) up = down := by
  funext p
  rw [uniform_rank ν measurable_up (up_map ν) p (Ico_subset_Icc_self (up_mem p)),
    up,sub_sub_cancel]

theorem down_map : (prior ν).map down = unitDraw := by
  have : NullSingletonClass ((prior ν).map up) := by
    rw [up_map,unitDraw]
    infer_instance
  rw [← up_rank ν]
  exact (RandomRank.scoreRank_preserving (prior ν) measurable_up).map_eq

theorem down_rank : RandomRank.scoreRank (prior ν) down = up := by
  funext p
  exact uniform_rank ν measurable_down (down_map ν) p (Ioc_subset_Icc_self (down_mem p))

private theorem same_mean : (∫ p, up p ∂prior ν) = ∫ p, down p ∂prior ν := by
  have he := congrArg (fun μ : Measure ℝ => ∫ x, x ∂μ) ((up_map ν).trans (down_map ν).symm)
  have hi : Measurable (fun x : ℝ => x) := measurable_id
  rwa [integral_map measurable_up.aemeasurable hi.aestronglyMeasurable,
    integral_map measurable_down.aemeasurable hi.aestronglyMeasurable] at he

theorem down_mean : (∫ p, down p ∂prior ν) = 1/2 := by
  have hi : Integrable down (prior ν) := .of_bound measurable_down.aestronglyMeasurable 1
    (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs,abs_of_pos (down_mem p).1]
      exact (down_mem p).2)
  have h := same_mean ν
  unfold up at h
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul] at h
  linarith

theorem up_mean : (∫ p, up p ∂prior ν) = 1/2 := (same_mean ν).trans (down_mean ν)

end ParticleReview.Intrinsic
