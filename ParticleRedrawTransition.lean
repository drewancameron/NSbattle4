module

public import RefreshPriorRedraw
public import RefreshRecords
import all RefreshBirth
import all ConditionalBirth

/-! # Physical transition of two live ranks under one prior redraw

For symmetric tests we may put the surviving label first. Its rank
is the minimum even when the fresh order breaks a tie between sites. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling NestedSampling.RefreshSchedule NestedSampling.ProofPlan Set
namespace ParticleReview
variable {d : ℕ} (M : Model d)

def redrawLow (X : Label 0 → Point d) := min (M.mass (X 0)) (M.mass (X 1))
def redrawHigh (X : Label 0 → Point d) := max (M.mass (X 0)) (M.mass (X 1))

theorem redraw_order (X : Label 0 → Point d) :
    0 ≤ redrawLow M X ∧ redrawLow M X ≤ redrawHigh M X ∧ redrawHigh M X ≤ 1 :=
  ⟨le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    (min_le_left _ _).trans (le_max_left _ _),max_le (M.mass_lt_one _).le (M.mass_lt_one _).le⟩

theorem redrawHigh_eq (ω : Noise M.toSamplerData 0) (k : ℕ) :
    redrawHigh M ((priorRedraw M).live 0 ω k) = (priorRedraw M).currentMass 0 ω k := by
  refine le_antisymm (max_le ((priorRedraw M).mass_live_le_currentMass _ _ _ 0)
    ((priorRedraw M).mass_live_le_currentMass _ _ _ 1)) (Finset.sup'_le _ _ ?_)
  intro i _
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

private theorem survivor_rank (X : Label 0 → Point d) (o : OrderCode 0) :
    let i := victim M.toSamplerData X o
    M.mass (X (i.succAbove 0)) = redrawLow M X ∧ M.mass (X i) = redrawHigh M X := by
  have hh := mass_le_victim (M := M) X o
  generalize victim M.toSamplerData X o = i at hh ⊢
  fin_cases i
  · change M.mass (X 1) = min _ _ ∧ M.mass (X 0) = max _ _
    exact ⟨(min_eq_right (hh 1)).symm,(max_eq_left (hh 1)).symm⟩
  · change M.mass (X 0) = min _ _ ∧ M.mass (X 1) = max _ _
    exact ⟨(min_eq_left (hh 0)).symm,(max_eq_right (hh 0)).symm⟩

def redrawTest (W : ℝ → ℝ → ℝ) (X : Label 0 → Point d) := W (M.mass (X 0)) (M.mass (X 1))

theorem redrawTest_sorted (W : ℝ → ℝ → ℝ) (hs : ∀ x y, W x y = W y x) (X : Label 0 → Point d) :
    redrawTest M W X = W (redrawLow M X) (redrawHigh M X) := by
  unfold redrawTest redrawLow redrawHigh
  rcases le_total (M.mass (X 0)) (M.mass (X 1)) with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,hs]

private theorem redraw_update (W : ℝ → ℝ → ℝ) (hs : ∀ x y, W x y = W y x)
    (X : Label 0 → Point d) (o : OrderCode 0) (z : Point d) :
    redrawTest M W (Function.update X (victim M.toSamplerData X o) z) =
      W (redrawLow M X) (M.mass z) := by
  rw [← (survivor_rank M X o).1]
  generalize victim M.toSamplerData X o = i
  fin_cases i
  · change redrawTest M W (Function.update X 0 z) = W (M.mass (X 1)) _
    simp [redrawTest,hs]
  · change redrawTest M W (Function.update X 1 z) = W (M.mass (X 0)) _
    simp [redrawTest]

def redrawStep (W : ℝ → ℝ → ℝ) (x y : ℝ) :=
  ∫ u in Ioo (0:ℝ) 1, W x (if u < y then u else x)

theorem redraw_transition (hT : M.T = 1) (W : ℝ → ℝ → ℝ)
    (hm : Measurable (fun p : ℝ × ℝ => W p.1 p.2))
    (hb : ∃ C, ∀ x y, |W x y| ≤ C) (hs : ∀ x y, W x y = W y x) (k : ℕ) :
    let S := priorRedraw M
    let μ := runLaw M.toSamplerData 0
    (∫ ω, redrawTest M W (S.live 0 ω (k+1)) ∂μ) =
      ∫ ω, redrawStep W (redrawLow M (S.live 0 ω k)) (redrawHigh M (S.live 0 ω k)) ∂μ := by
  intro S μ
  obtain ⟨C,hC⟩ := hb
  let D := M.toSamplerData
  let X := S.historyLive 0 k
  let F (z : DeletionHistory D 0 k × Fresh D 0) :=
    W (redrawLow M (X z.1)) (M.mass (S.birthFromHistory 0 k z))
  let P := pastLaw D 0 k
  let Q := freshLaw D 0
  have hp := history_fresh_preserving D 0 k
  have hh := (measurePreserving_fst (μ := P) (ν := Q)).comp hp
  have hX : Measurable X := S.measurable_historyLive _ _
  have hL : Measurable (fun h => redrawLow M (X h)) :=
    (M.measurable_mass.comp ((measurable_pi_apply 0).comp hX)).min
      (M.measurable_mass.comp ((measurable_pi_apply 1).comp hX))
  have hF : Measurable F := hm.comp ((hL.comp measurable_fst).prodMk
    (M.measurable_mass.comp (S.measurable_birthFromHistory _ _)))
  have hi : Integrable F (P.prod Q) :=
    .of_bound hF.aestronglyMeasurable C (ae_of_all _ fun _ => hC _ _)
  have he (h : DeletionHistory D 0 k) :
      (∫ v, F (h,v) ∂Q) = redrawStep W (redrawLow M (X h)) (redrawHigh M (X h)) := by
    let x := redrawLow M (X h)
    let y := redrawHigh M (X h)
    let f := fun z => W x (M.mass z)
    have hf : Measurable f := hm.comp (measurable_const.prodMk M.measurable_mass)
    have ha := S.integral_birthFromHistory 0 k h f hf (fun _ => hC _ _)
    refine ha.trans ?_
    simp only [survivorRefreshMean,Nat.cast_zero,zero_add,div_one]
    rw [Finset.sum_eq_single_of_mem (0 : Fin (0+1)) (Finset.mem_univ _) (fun j _ hj => (hj (by omega)).elim)]
    change refreshProduct M (priorRedraw M).moves
      (M.mass (X h (victim M.toSamplerData (X h) h.2.2))) f (X h ((victim M.toSamplerData (X h) h.2.2).succAbove 0)) = _
    rw [priorRedraw_moves,hT,(survivor_rank M (X h) h.2.2).2]
    simp only [List.replicate_one,refreshProduct,List.foldr_cons,List.foldr_nil,refreshStep,
      Kernel.const_apply,f,(survivor_rank M (X h) h.2.2).1]
    let g := fun u => W x (if u < y then u else x)
    have hg : Measurable g := hm.comp (measurable_const.prodMk
      (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_id measurable_const))
    change _ = ∫ u, g u ∂volume.restrict (Ioo (0:ℝ) 1)
    rw [← M.map_mass,integral_map M.measurable_mass.aemeasurable hg.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun z => by by_cases ht : M.mass z < y <;> simp [g,ht,← show y = redrawHigh M (X h) from rfl,x])
  calc
    _ = ∫ z, F z ∂P.prod Q := by
      rw [← integral_pullback hp hF]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [RefreshSchedule.live,F,X,RefreshSchedule.birthFromHistory,RefreshSchedule.historyLive_eq,D]
      exact redraw_update M W hs _ _ _
    _ = ∫ h, ∫ v, F (h,v) ∂Q ∂P := integral_prod F hi
    _ = _ := by
      rw [← integral_pullback hh hF.stronglyMeasurable.integral_prod_right'.measurable]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [he,X,Function.comp_apply,D,RefreshSchedule.historyLive_eq]

end ParticleReview
