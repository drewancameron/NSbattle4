module

public import ParticleSharedFlagLaw
public import ParticleSharedRefresh

/-! # Shared exact redraws on the two-flag plateau

A single uniform can simulate the exact kernel for the representation
argument. Equality of labelled history laws transfers inference to the
two uniforms used by any implementation of the shared auxiliary. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
open scoped ENNReal
namespace ParticleReview.Shared.Flag
open Slice.Example

private theorem average (x : Fin 2 × ℝ) (f : Aux → ℝ≥0∞) :
    (∫⁻ w, f w ∂D x) = 2⁻¹ * f (Sum.inl ()) + 2⁻¹ * f (Sum.inr x.1) := by
  have hm : Measurable f := by
    intro B _
    exact measurableSet_sum_iff.mpr ⟨(Set.to_countable _).measurableSet,
      (Set.to_countable _).measurableSet⟩
  rw [D_eq, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac' _ hm, lintegral_dirac' _ hm]
  rfl

theorem law_eq (a : ℝ) (x : Fin 2 × ℝ) :
    law D Q measurable_z (a,x) =
      (2⁻¹ : ℝ≥0∞) • Slice.exact prior z a x +
      (2⁻¹ : ℝ≥0∞) • Slice.exact (Q (Sum.inr x.1)) z a x := by
  ext B hB
  rw [law_apply' (D := D) (Q := Q) measurable_z a x hB,average,
    Measure.add_apply,Measure.smul_apply,Measure.smul_apply]
  rfl

theorem law_mean (a : ℝ) (x : Fin 2 × ℝ) {f : Fin 2 × ℝ → ℝ} {B : ℝ}
    (hf : Measurable f) (hb : ∀ y, |f y| ≤ B) :
    (∫ y, f y ∂law D Q measurable_z (a,x)) =
      (1-1/2) * (∫ y, f y ∂Slice.exact (Q (Sum.inr x.1)) z a x) +
      (1/2) * (∫ y, f y ∂Slice.exact prior z a x) := by
  have hi (μ : Measure (Fin 2 × ℝ)) [IsProbabilityMeasure μ] :
      Integrable f ((2⁻¹ : ℝ≥0∞) • μ) :=
    (Integrable.of_bound (μ := μ) hf.aestronglyMeasurable B
      (ae_of_all _ fun y => hb y)).smul_measure (by simp)
  rw [law_eq,integral_add_measure (hi _) (hi _),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_inv,ENNReal.toReal_ofNat,smul_eq_mul,smul_eq_mul]
  ring

theorem representable {F : ℝ → Fin 2 × ℝ → ℝ → Fin 2 × ℝ}
    (hd : ∀ a x, unitDraw.map (F a x) = law D Q measurable_z (a,x)) :
    Slice.Representable prior z F := by
  have hm (i : Fin 2) : Measurable (fun y => z (i,y)) :=
    measurable_z.comp measurable_prodMk_left
  choose G hg he using fun i => Slice.sampler unitDraw (hm i)
  have hr (i : Fin 2) : Slice.Representable unitDraw (fun y => z (i,y)) (G i) := by
    have hn := atomless (Sum.inr i)
    rw [Q_inr,Measure.map_map measurable_z measurable_prodMk_left] at hn
    have : NullSingletonClass (unitDraw.map (fun y => z (i,y))) := hn
    exact Slice.represent_section (hm i) (positive i) (he i)
  have hj := Slice.flag_representable ν unitDraw measurable_z hg hr
  refine represent_mix measurable_z uniform hj (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) ?_
  intro a _ _ x _ f B hf hb
  have hG : Measurable (G x.1 a x.2) := (hg x.1).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hmap : unitDraw.map (fun u => (x.1,G x.1 a x.2 u)) =
      Slice.exact (Q (Sum.inr x.1)) z a x := by
    rw [retained_exact,← he,Measure.map_map measurable_prodMk_left hG]
    rfl
  rw [hd, hmap]
  exact law_mean a x hf hb

theorem sampler :
    ∃ F : ℝ → Fin 2 × ℝ → ℝ → Fin 2 × ℝ,
      Measurable (fun t : ℝ × (Fin 2 × ℝ) × ℝ => F t.1 t.2.1 t.2.2) ∧
      (∀ a x, unitDraw.map (F a x) = law D Q measurable_z (a,x)) ∧
      Slice.Representable prior z F := by
  obtain ⟨f,hf,hl⟩ := Conull.uniform_draw (law D Q measurable_z)
  let F := fun a x => f (a,x)
  have hd : ∀ a x, unitDraw.map (F a x) = law D Q measurable_z (a,x) := fun a x => hl (a,x)
  exact ⟨F,hf.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd),
    hd,representable hd⟩

theorem measurable_score : Measurable score :=
  Measurable.ite (measurableSet_lt measurable_z measurable_const) measurable_const measurable_const

theorem inference (S : Draws D Q z unitDraw unitDraw) :
    Slice.Inference prior (unitDraw.prod unitDraw) z (exactDraw S.d S.G) score := by
  obtain ⟨F,hF,hd,hr⟩ := sampler
  have hs : ∀ᵐ x ∂prior, 0 < score x ↔ z x < 1/2 :=
    ae_of_all _ fun x => by unfold score; split <;> simp_all
  have h := hr.inference measurable_z uniform hF measurable_score
    (fun x => by unfold score; split <;> norm_num)
    ⟨1,fun x => by unfold score; split <;> norm_num⟩ (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) hs
  have hm := measurable_exactDraw S.md S.mG
  exact h.same measurable_z measurable_score hm
    (Slice.direct_identical prior unitDraw (unitDraw.prod unitDraw) measurable_z hF hm
      fun a x => (hd a x).trans (exactDraw_map measurable_z S.md S.aux S.mG S.redraw a x).symm)

end ParticleReview.Shared.Flag
