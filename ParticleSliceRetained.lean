module

public import ParticleSliceInference
public import ParticleSliceSection
public import ParticleSliceExample
public import ParticlePoolProduct

/-! # Stopped inference with exact conditional redraws at a retained flag

Each flag uses its own strict conditional rank distribution. The redraw
holds the full seed on a null cut. The update is fixed before the
tolerance, deadline and reported marks. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Slice

variable {X : Type} [MeasurableSpace X] {r : ℕ}

theorem retained (ν : Measure (Fin r)) (π : Measure X)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure π] [StandardBorelSpace X]
    {z L : Fin r × X → ℝ} {a : ℝ} (hν : ∀ i, ν {i} ≠ 0)
    (hz : Measurable z) (hu : (ν.prod π).map z = unitDraw)
    (hp : ∀ i b, 0 < b → 0 < cdf π (fun y => z (i,y)) b)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (ha : 0 < a) (ha1 : a ≤ 1) (hs : ∀ᵐ x ∂ν.prod π, 0 < L x ↔ z x < a) :
    ∃ F : ℝ → Fin r × X → ℝ → Fin r × X,
      Measurable (fun t : ℝ × (Fin r × X) × ℝ => F t.1 t.2.1 t.2.2) ∧
      (∀ a x u, (F a x u).1 = x.1) ∧
      (∀ a x, unitDraw.map (F a x) =
        (Slice.exact π (fun y => z (x.1,y)) a x.2).map (Prod.mk x.1)) ∧
      Inference (ν.prod π) unitDraw z F L := by
  have hm (i : Fin r) : Measurable (fun x => z (i,x)) := hz.comp measurable_prodMk_left
  choose G hg hd using fun i => sampler π (hm i)
  have hr (i : Fin r) : Representable π (fun x => z (i,x)) (G i) := by
    have hac : ((Measure.dirac i).prod π).map z ≪ (ν.prod π).map z :=
      ((Pool.dirac_ac ν hν i).prod Measure.AbsolutelyContinuous.rfl).map hz
    rw [hu, Measure.dirac_prod, Measure.map_map hz measurable_prodMk_left] at hac
    have : NullSingletonClass unitDraw := by unfold unitDraw; infer_instance
    have : NullSingletonClass (π.map (fun x => z (i,x))) :=
      ⟨fun _ => hac (measure_singleton _)⟩
    exact represent_section (hm i) (hp i) (hd i)
  let F := fun a (p : Fin r × X) u => (p.1, G p.1 a p.2 u)
  have hG : Measurable (fun t : Fin r × ℝ × X × ℝ => G t.1 t.2.1 t.2.2.1 t.2.2.2) :=
    measurable_from_prod_countable_right hg
  have hF : Measurable (fun t : ℝ × (Fin r × X) × ℝ => F t.1 t.2.1 t.2.2) :=
    measurable_snd.fst.fst.prodMk (hG.comp (measurable_snd.fst.fst.prodMk
      (measurable_fst.prodMk (measurable_snd.fst.snd.prodMk measurable_snd.snd))))
  refine ⟨F,hF,fun _ _ _ => rfl,?_,
    (flag_representable ν π hz hg hr).inference hz hu hF hL h0 hb ha ha1 hs⟩
  intro b x
  have hg' : Measurable (G x.1 b x.2) := (hg x.1).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [← hd,Measure.map_map measurable_prodMk_left hg']
  rfl

namespace Example

def score (p : Fin 2 × ℝ) : ℝ := if z p < 1/2 then 1 else 0

theorem stopped :
    ∃ F : ℝ → Fin 2 × ℝ → ℝ → Fin 2 × ℝ,
      Measurable (fun t : ℝ × (Fin 2 × ℝ) × ℝ => F t.1 t.2.1 t.2.2) ∧
      (∀ a x u, (F a x u).1 = x.1) ∧
      (∀ a x, unitDraw.map (F a x) =
        (Slice.exact unitDraw (fun y => z (x.1,y)) a x.2).map (Prod.mk x.1)) ∧
      Inference (ν.prod unitDraw) unitDraw z F score := by
  refine retained ν unitDraw full measurable_z uniform positive
    (Measurable.ite (measurableSet_lt measurable_z measurable_const)
      measurable_const measurable_const)
    (fun x => by unfold score; split <;> norm_num)
    ⟨1, fun x => by unfold score; split <;> norm_num⟩
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) (ae_of_all _ fun x => ?_)
  unfold score; split <;> simp_all

end Example
end ParticleReview.Slice
