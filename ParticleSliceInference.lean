module

public import ParticleSliceReports

/-! # Inference by localisation on each fixed horizon

The update is fixed before the tolerance. The auxiliary finite list and
its clock reference can depend on the horizon beyond the crossing. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Slice
open Pool Menu Location

variable {X Ω Λ : Type} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Λ]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Λ} [IsProbabilityMeasure ν]
    {z L : X → ℝ} {F : ℝ → X → Ω → X} {G : ℝ → X → ℝ → X}
    {J : ℝ → X → Λ → X} {δ a : ℝ}

structure Inference (π : Measure X) [IsProbabilityMeasure π] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (z : X → ℝ) (F : ℝ → X → Ω → X) (L : X → ℝ) : Prop where
  escape : ∀ {H c : ℝ}, 0 ≤ H → 0 < c → c < r H → Small π μ z F (Slice.escape z c H)
  comparison : ∀ {δ : ℝ}, 0 < δ → ∃ t, DirectStop π μ z F L δ t ∧
    ∀ {H : ℝ}, t < H → Small π μ z F (missed z L δ H) ∧
      ∃ (l : List (Stage π)) (hl : 0 < l.length) (D : Space l hl z),
        Compared μ F D (probs l) L δ t

theorem Inference.stopped (h : Inference π μ z F L) (hδ : 0 < δ) :
    ∃ t, DirectStop π μ z F L δ t ∧
      ∀ {u : X → ℝ}, Measurable u → (∃ U : ℝ, ∀ x, |u x| ≤ U) →
        ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧ DirectReports π μ z F
          L u δ t (∫ x, u x ∂π) ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π)) V W := by
  obtain ⟨t,ht,all⟩ := h.comparison hδ
  obtain ⟨_,_,_,_,rep⟩ := all (lt_add_one t)
  refine ⟨t,ht,fun {_} hu bu => ?_⟩
  obtain ⟨V,W,hV,hW,hd,_⟩ := rep hu bu
  exact ⟨V,W,hV,hW,hd⟩

theorem Inference.same (h : Inference π μ z F L) (hz : Measurable z) (hL : Measurable L)
    (hm : Measurable (fun s : ℝ × X × Λ => J s.1 s.2.1 s.2.2))
    (he : SameLaw π μ ν z F J) : Inference π ν z J L := by
  refine ⟨fun {H c} hH hc hcH =>
    (h.escape hH hc hcH).same (measurableSet_escape hz c H) he,fun {δ} hδ => ?_⟩
  obtain ⟨t,stop,all⟩ := h.comparison hδ
  refine ⟨t,he.stop hz hL hm stop,fun {H} hH => ?_⟩
  obtain ⟨hr,l,hl,D,rep⟩ := all hH
  refine ⟨hr.same (measurableSet_missed hz hL δ H) he,l,hl,D,fun {_} hu bu => ?_⟩
  obtain ⟨V,W,hV,hW,hd,ref⟩ := rep hu bu
  exact ⟨V,W,hV,hW,he.reports hz hL hm hu hd,ref⟩

theorem Representable.inference [StandardBorelSpace X] (h : Representable π z G)
    (hz : Measurable z) (hu : π.map z = unitDraw)
    (hm : Measurable (fun s : ℝ × X × ℝ => G s.1 s.2.1 s.2.2))
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (ha : 0 < a) (ha1 : a ≤ 1) (hs : ∀ᵐ x ∂π, 0 < L x ↔ z x < a) :
    Inference π unitDraw z G L := by
  obtain ⟨B,hb⟩ := hb
  refine ⟨fun {_ _} => h.escape hz hu hm,fun {δ} hδ => ?_⟩
  obtain ⟨_,_,D,_⟩ := h.localize hz hu hm (show (0:ℝ) < 1 from zero_lt_one)
  obtain ⟨_,t,ht,hcross,_,_⟩ := D.targetCrossing hz hL h0 hb ha ha1 hs hδ
  have all {H : ℝ} (hH : t < H) :
      DirectStop π unitDraw z G L δ t ∧ Small π unitDraw z G (missed z L δ H) ∧
      ∃ (l : List (Stage π)) (hl : 0 < l.length) (D : Space l hl z),
        Compared unitDraw G D (probs l) L δ t := by
    have hr : 0 < r H := Real.exp_pos _
    obtain ⟨l,hl,D,F,hF,he,hg⟩ := h.localize hz hu hm (half_pos hr)
    obtain ⟨stop,miss,rep⟩ := staged_reports D hz (continuous_probs l) hF he hm hg hL h0 hb
      ha ha1 hs hδ ht hcross hH (half_lt_self hr)
    exact ⟨stop,miss,l,hl,D,rep⟩
  exact ⟨t,(all (lt_add_one t)).1,fun {_} hH => (all hH).2⟩

end ParticleReview.Slice
