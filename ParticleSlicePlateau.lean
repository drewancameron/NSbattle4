module

public import ParticleSlicePrior

/-! # Structural zeros with and without movement between flags

On the same binary score and ranking, holding the score flag can leave
a zero-only cloud trapped. A full finite pool and an exact full draw
both reach a positive deletion almost surely on each row. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview
namespace Pool.Binary

theorem full_redraws {m : ℕ} (hm : 0 < m) :
    Slice.Full (prior.prod unitDraw) rank L (1/2) ∧
    Slice.Reaches (prior.prod unitDraw) (blockLaw (prior.prod unitDraw) m) rank L
      (sample m rank (fun _ => id)) (m * (1/2) / (m+1)) ∧
    ∀ n δ, (1/2 : ℝ)^(n+2) ≤
      (directLaw (prior.prod unitDraw) (blockLaw (unitDraw.prod unitDraw) m) n).real
        {ζ | directIndex rank (sample m rank replacePair) L δ n ζ = 0} := by
  have hp : {p | 0 < score p} = (({1} : Set (Fin 2)) ×ˢ (univ : Set ℝ)) := by
    ext ⟨i,y⟩
    fin_cases i <;> norm_num [score]
  have ha : (prior {p | 0 < score p}).toReal = 1/2 := by
    rw [hp,prior,Measure.prod_prod,measure_univ,mul_one,flag_mass,ENNReal.toReal_ofReal (by norm_num)]
  have hL : Measurable score := Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    measurable_const measurable_const
  have h0 : ∀ x, 0 ≤ score x := fun x => by unfold score; split <;> norm_num
  have hb : ∃ B : ℝ, ∀ x, |score x| ≤ B := ⟨1,fun x => by unfold score; split <;> norm_num⟩
  have hpos : 0 < (prior {p | 0 < score p}).toReal := ha.trans_gt (by norm_num)
  have h := Slice.score prior hL h0 hb hpos
  have p := Slice.pool_score_reaches prior hm hL h0 hb hpos
  rw [ha] at h p
  exact ⟨h,p,miss_lower_real m⟩

end Pool.Binary

namespace Slice.Example

theorem fixed_rows :
    ∃ F : ℝ → Fin 2 × ℝ → ℝ → Fin 2 × ℝ,
      Measurable (fun t : ℝ × (Fin 2 × ℝ) × ℝ => F t.1 t.2.1 t.2.2) ∧
      (∀ a x u, (F a x u).1 = x.1) ∧
      (∀ a x, unitDraw.map (F a x) =
        (Slice.exact unitDraw (fun y => z (x.1,y)) a x.2).map (Prod.mk x.1)) ∧
      Laws (ν.prod unitDraw) unitDraw z score F (1/4) := by
  obtain ⟨F,hF,hkeep,hd,h⟩ := stopped
  have hL : Measurable score := Measurable.ite (measurableSet_lt measurable_z measurable_const)
    measurable_const measurable_const
  have hs : ∀ᵐ x ∂ν.prod unitDraw, 0 < score x ↔ z x < 1/2 := by
    exact ae_of_all _ fun x => by unfold score; split <;> simp_all
  have he := retained_section_drift ν unitDraw full measurable_z uniform positive hL
    (by norm_num : (0:ℝ) < 1/2) hs
  refine ⟨F,hF,hkeep,hd,h,reaches measurable_z hL
    (fun x => by unfold score; split <;> norm_num)
    ⟨1,fun x => by unfold score; split <;> norm_num⟩ hF
    (measurableSet_lt measurable_const measurable_z) (rank_pos measurable_z uniform) ?_
    (by norm_num) (by norm_num) ?_⟩
  · intro v x hv _ _
    rw [hd]
    exact (he x.1 (z v) hv x.2).1
  · intro v x hv _ _
    rw [hd]
    apply le_trans _ (he x.1 (z v) hv x.2).2
    have hl (i : Fin 2) : 1/4 ≤ cdf unitDraw (fun y => z (i,y)) (1/2) := by
      fin_cases i
      · exact (show (1:ℝ)/4 ≤ 3/4 by norm_num).trans_eq half_zero.symm
      · exact half_one.ge
    exact hl x.1

end Slice.Example
end ParticleReview
