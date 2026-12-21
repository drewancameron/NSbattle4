module

public import RankPresentation
public import RefreshPriorRedraw
public import PriorMass

/-! # Quantile presentations for attempted prior redraws

A measurable map of a uniform rank supplies the target prior. Strict decrease
of the target likelihood in rank keeps every comparison, including ties and
the mass-zero endpoint. The attempted redraw ignores the seed pathwise. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace NestedSampling
variable {d : ℕ} (M : Model d)

namespace RefreshSchedule

/-- Freeze the seed in a realization of the constant prior kernel. This gives
the same proposed point for every seed at each fixed attempt and noise pair. -/
def seedFreeRedraw : RefreshSchedule M where
  kernel := (priorRedraw M).kernel
  markov := (priorRedraw M).markov
  draw i _ := (priorRedraw M).draw i 0
  measurable_draw i := ((priorRedraw M).measurable_draw i).comp
    (measurable_const.prodMk measurable_snd)
  law i _ := (priorRedraw M).law i 0

theorem seedFreeRedraw_reversible : (seedFreeRedraw M).Reversible :=
  priorRedraw_reversible M

end RefreshSchedule

namespace RankPresentation
open RefreshSchedule
variable {E : Type*} [MeasurableSpace E] (Q : ℝ → E) (hQ : Measurable Q)
  (L : E → ℝ) (hL : Measurable L) (hnonneg : ∀ y, 0 ≤ L y)
  (horder : StrictAntiOn (L ∘ Q) (Ico (0:ℝ) 1))

/-- The target law is determined by Q on the open unit interval. The order
assumption includes zero so comparison is valid at every original state. -/
def ofQuantile : RankPresentation (seedFreeRedraw M) E where
  encode := Q ∘ M.mass
  measurable_encode := hQ.comp M.measurable_mass
  likelihood := L
  measurable_likelihood := hL
  nonneg := hnonneg
  order x y := horder.lt_iff_gt ⟨ENNReal.toReal_nonneg,M.mass_lt_one x⟩
    ⟨ENNReal.toReal_nonneg,M.mass_lt_one y⟩
  draw i _ w := Q (M.mass ((priorRedraw M).draw i 0 w))
  measurable_draw i := (hQ.comp M.measurable_mass).comp
    (((priorRedraw M).measurable_draw i).comp (measurable_const.prodMk measurable_snd))
  intertwine _ _ _ := rfl

theorem ofQuantile_prior :
    (ofQuantile M Q hQ L hL hnonneg horder).prior = (volume.restrict (Ioo (0:ℝ) 1)).map Q := by
  change M.prior.map (Q ∘ M.mass) = _
  rw [← Measure.map_map hQ M.measurable_mass, M.map_mass]

/-- Each attempted destination has the original target prior at every seed,
including seeds outside the image of the quantile map. -/
theorem ofQuantile_law (i : Fin M.T) (y : E) :
    (M.toSamplerData.proposal.prod unitDraw).map
      ((ofQuantile M Q hQ L hL hnonneg horder).draw i y) =
        (ofQuantile M Q hQ L hL hnonneg horder).prior := by
  change (M.toSamplerData.proposal.prod unitDraw).map
    ((Q ∘ M.mass) ∘ (priorRedraw M).draw i 0) = M.prior.map (Q ∘ M.mass)
  rw [← Measure.map_map (hQ.comp M.measurable_mass)
    ((priorRedraw M).measurable_draw i).of_uncurry_left, (priorRedraw M).law]
  rfl

/-- A likelihood with a downward jump of size one half at the median rank. -/
def lineJumpLikelihood (z : ℝ × ℝ) : ℝ :=
  (max (1 - z.1) 0 + if z.1 < 1/2 then 1 else 0) / 2

theorem lineJumpLikelihood_measurable : Measurable lineJumpLikelihood := by
  unfold lineJumpLikelihood
  exact (((measurable_const.sub measurable_fst).max measurable_const).add
    (Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      measurable_const measurable_const)).div_const _

theorem lineJumpLikelihood_nonneg (z : ℝ × ℝ) : 0 ≤ lineJumpLikelihood z := by
  unfold lineJumpLikelihood
  split <;> positivity

theorem lineJumpLikelihood_order :
    StrictAntiOn (lineJumpLikelihood ∘ (fun t : ℝ => (t,0))) (Ico (0:ℝ) 1) := by
  intro a ha b hb hab
  simp only [Function.comp_apply,lineJumpLikelihood,max_eq_left (sub_nonneg.mpr ha.2.le),
    max_eq_left (sub_nonneg.mpr hb.2.le)]
  split_ifs <;> linarith

/-- A uniform prior along a line segment in the plane and a discontinuous
likelihood, using the same fixed number of attempted redraws. -/
def lineJump : RankPresentation (seedFreeRedraw M) (ℝ × ℝ) :=
  ofQuantile M (fun t : ℝ => (t,0)) (measurable_id.prodMk measurable_const)
    lineJumpLikelihood lineJumpLikelihood_measurable lineJumpLikelihood_nonneg lineJumpLikelihood_order

theorem lineJump_prior :
    (lineJump M).prior = (volume.restrict (Ioo (0:ℝ) 1)).map (fun t => (t,0)) :=
  ofQuantile_prior M _ _ _ _ _ _

theorem lineJump_law (i : Fin M.T) (y : ℝ × ℝ) :
    (M.toSamplerData.proposal.prod unitDraw).map ((lineJump M).draw i y) = (lineJump M).prior :=
  ofQuantile_law M _ _ _ _ _ _ i y

theorem lineJump_prior_singular : (lineJump M).prior ⟂ₘ (volume : Measure (ℝ × ℝ)) := by
  let A := (univ : Set ℝ) ×ˢ ({0} : Set ℝ)
  have hA : MeasurableSet A := MeasurableSet.univ.prod (measurableSet_singleton _)
  refine ⟨Aᶜ,hA.compl,?_,?_⟩
  · have he : (fun t : ℝ => (t,(0:ℝ))) ⁻¹' Aᶜ = ∅ := by ext; simp [A]
    have hm : Measurable (fun t : ℝ => (t,(0:ℝ))) := measurable_id.prodMk measurable_const
    rw [lineJump_prior,Measure.map_apply hm hA.compl,he,
      measure_empty]
  · rw [compl_compl,Measure.volume_eq_prod,Measure.prod_prod]
    simp

/-- The discontinuity persists on the line segment carrying the prior. -/
theorem lineJump_discontinuous :
    ¬ ContinuousWithinAt (lineJump M).likelihood (Ioo (0:ℝ) 1 ×ˢ {0}) (1/2,0) := by
  intro h
  obtain ⟨δ,hδ,hbound⟩ := Metric.continuousWithinAt_iff.mp h (1/2) (by norm_num)
  let u : ℝ := 1/2 - min (δ/2) (1/4)
  have hu : u ∈ Ioo (0:ℝ) 1 := by
    unfold u
    constructor <;> linarith [min_le_right (δ/2) (1/4:ℝ),lt_min (half_pos hδ) (by norm_num : (0:ℝ) < 1/4)]
  have hu' : u < 1/2 := sub_lt_self _ (lt_min (half_pos hδ) (by norm_num))
  have hd : dist (u,(0:ℝ)) (1/2,0) < δ := by
    rw [Prod.dist_eq,Real.dist_eq,dist_self,abs_of_neg (sub_neg.mpr hu')]
    refine max_lt ?_ hδ
    unfold u
    linarith [min_le_left (δ/2) (1/4:ℝ)]
  have hb := hbound (x := (u,0)) ⟨hu,rfl⟩ hd
  change dist (lineJumpLikelihood (u,0)) (lineJumpLikelihood (1/2,0)) < 1/2 at hb
  rw [Real.dist_eq,abs_lt] at hb
  norm_num [lineJumpLikelihood,hu',max_eq_left (sub_nonneg.mpr hu.2.le)] at hb
  linarith

end RankPresentation
end NestedSampling
