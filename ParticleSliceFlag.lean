module

public import ParticleSliceFibre
public import ParticleSlicePatch

/-! # Exact conditional redraw within a retained flag

Take a finite list of stages for each flag at the same lower cut.
Concatenation preserves the original flag at each stage and acts only
through the list for that flag. This includes flags of prior mass zero. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Slice

variable {r : ℕ} {X : Type} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
    (ν : Measure (Fin r)) {z f : Fin r × X → ℝ} {B : ℝ}

def flagList (l : Fin r → List (Stage π)) (J : List (Fin r)) : List (Stage (ν.prod π)) :=
  J.flatMap fun i => (l i).map (onFlag ν i)

theorem applyList_flagList (l : Fin r → List (Stage π)) (J : List (Fin r)) (hJ : J.Nodup)
    (hz : Measurable z) (a : ℝ) (hf : Measurable f) (hb : ∀ p, |f p| ≤ B)
    (i : Fin r) (x : X) :
    applyList z a (flagList ν l J) f (i,x) =
      if i ∈ J then applyList (fun y => z (i,y)) a (l i) (fun y => f (i,y)) x else f (i,x) := by
  induction J generalizing x with
  | nil => simp [applyList,flagList]
  | cons j J ih =>
    obtain ⟨hj,hrest⟩ := List.nodup_cons.mp hJ
    let g := applyList z a (flagList ν l J) f
    have hg := properties hz a (flagList ν l J) hf hb
    have he : applyList z a (flagList ν l (j :: J)) f =
        applyList z a ((l j).map (onFlag ν j)) g := by
      simp only [g,flagList,List.flatMap_cons,applyList,List.foldr_append]
    rw [he]
    by_cases hij : i = j
    · subst j
      have htail : (fun y => g (i,y)) = fun y => f (i,y) :=
        funext fun y => (ih hrest y).trans (ite_eq_right hj)
      rw [applyList_onFlag ν i (l i) hz a hg.1 hg.2 x,htail,ite_eq_left List.mem_cons_self]
    · rw [applyList_offFlag ν hij (l j) hz a hg.1 hg.2 x]
      simpa only [List.mem_cons,hij,false_or] using ih hrest x

theorem flag_representable [IsProbabilityMeasure ν] (π : Measure X) [IsProbabilityMeasure π]
    (hz : Measurable z) {G : Fin r → ℝ → X → ℝ → X}
    (hg : ∀ i, Measurable (fun t : ℝ × X × ℝ => G i t.1 t.2.1 t.2.2))
    (hr : ∀ i, Representable π (fun x => z (i,x)) (G i)) :
    Representable (ν.prod π) z (fun a p u => (p.1, G p.1 a p.2 u)) := by
  intro c hc
  choose l hl h using fun i => hr i c hc
  refine ⟨flagList ν l (List.finRange r),?_,?_⟩
  · obtain ⟨i⟩ := nonempty_of_isProbabilityMeasure ν
    obtain ⟨s,hs⟩ := List.exists_mem_of_length_pos (hl i)
    exact List.length_pos_of_mem (List.mem_flatMap_of_mem (List.mem_finRange i)
      (List.mem_map_of_mem (f := onFlag ν i) hs))
  · rintro a ha ha1 ⟨i,x⟩ hx f B hf hb
    have hm : Measurable (G i a x) := (hg i).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [applyList_flagList ν l _ (List.nodup_finRange r) hz a hf hb i x,
      ite_eq_left (List.mem_finRange i)]
    refine (h i a ha ha1 x hx (f := fun y => f (i,y)) (hf.comp measurable_prodMk_left)
      (fun y => hb (i,y))).trans ?_
    change _ = ∫ y, f y ∂unitDraw.map (Prod.mk i ∘ G i a x)
    rw [← Measure.map_map measurable_prodMk_left hm,
      integral_map measurable_prodMk_left.aemeasurable hf.aestronglyMeasurable]

end ParticleReview.Slice
