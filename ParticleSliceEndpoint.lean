module

public import ParticleSliceInference
public import ParticleSliceAlmost
public import ParticleSliceRetainedDrift

/-! # Fixed rows and stopped inference for exact strict redraws

A measurable implementation may use its own fixed event space. It suffices
to implement the specified kernel at every eligible seed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Slice
open Pool Menu

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] [StandardBorelSpace X]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z L : X → ℝ} {F : ℝ → X → Ω → X} {q : ℝ}

structure Laws (π : Measure X) [IsProbabilityMeasure π] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (z L : X → ℝ) (F : ℝ → X → Ω → X) (q : ℝ) : Prop
    extends Inference π μ z F L, Reaches π μ z L F q

theorem implemented (hz : Measurable z) (hu : π.map z = unitDraw) (hL : Measurable L)
    (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hq : 0 < q) (hq1 : q ≤ 1) (hs : ∀ᵐ x ∂π, 0 < L x ↔ z x < q)
    (hF : Measurable (fun s : ℝ × X × Ω => F s.1 s.2.1 s.2.2))
    (hd : ∀ a x, z x ≤ a → μ.map (F a x) = Slice.exact π z a x) :
    Laws π μ z L F q := by
  obtain ⟨G,hG,hg⟩ := sampler π hz
  have h := (represent_exact hz hu hg).inference hz hu hG hL h0 hb hq hq1 hs
  have he := direct_identical_le π unitDraw μ hz hG hF fun a x hx =>
    (hg a x).trans (hd a x hx).symm
  exact ⟨h.same hz hL hF he,exact_reaches hz hu hL h0 hb hq hq1 hs hF (fun a x _ => hd a x)⟩

def Full (π : Measure X) [IsProbabilityMeasure π] (z L : X → ℝ) (q : ℝ) : Prop :=
  ∃ F : ℝ → X → ℝ → X, Measurable (fun s : ℝ × X × ℝ => F s.1 s.2.1 s.2.2) ∧
    (∀ a x, unitDraw.map (F a x) = Slice.exact π z a x) ∧ Laws π unitDraw z L F q

theorem ranked (hz : Measurable z) (hu : π.map z = unitDraw) (hL : Measurable L)
    (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hq : 0 < q) (hq1 : q ≤ 1) (hs : ∀ᵐ x ∂π, 0 < L x ↔ z x < q) :
    Full π z L q := by
  obtain ⟨F,hF,hd⟩ := sampler π hz
  exact ⟨F,hF,hd,implemented hz hu hL h0 hb hq hq1 hs hF fun a x _ => hd a x⟩

variable {r : ℕ} {w A : Fin r × X → ℝ} {G : ℝ → Fin r × X → Ω → Fin r × X}

/-- A single retained-coordinate sampler, compared at every tolerance.
The waiting estimate uses the smallest positive-score mass across flags. -/
theorem implemented_retained (ν : Measure (Fin r)) (π : Measure X) (μ : Measure Ω)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure π] [IsProbabilityMeasure μ]
    (hν : ∀ i, ν {i} ≠ 0) (hw : Measurable w) (hu : (ν.prod π).map w = unitDraw)
    (hp : ∀ i b, 0 < b → 0 < cdf π (fun y => w (i,y)) b)
    (hL : Measurable A) (h0 : ∀ x, 0 ≤ A x) (hb : ∃ B : ℝ, ∀ x, |A x| ≤ B)
    (hq : 0 < q) (hq1 : q ≤ 1) (hs : ∀ᵐ x ∂ν.prod π, 0 < A x ↔ w x < q)
    (hG : Measurable (fun t : ℝ × (Fin r × X) × Ω => G t.1 t.2.1 t.2.2))
    (hd : ∀ a x, w x ≤ a → μ.map (G a x) =
      (Slice.exact π (fun y => w (x.1,y)) a x.2).map (Prod.mk x.1)) :
    ∃ b : ℝ, 0 < b ∧ IsLeast (Set.range (fun i => cdf π (fun y => w (i,y)) q)) b ∧
      Laws (ν.prod π) μ w A G b := by
  obtain ⟨F,hF,_,hf,h⟩ := retained ν π hν hw hu hp hL h0 hb hq hq1 hs
  have he := direct_identical_le (ν.prod π) unitDraw μ hw hF hG fun a x hx =>
    (hf a x).trans (hd a x hx).symm
  obtain ⟨pos,b,hb',hb1,hmin,drift⟩ := retained_drift ν π μ hν hw hu hp hL hq hs (fun a x _ => hd a x)
  refine ⟨b,hb',hmin,h.same hw hL hG he,reaches hw hL h0 hb hG
    (measurableSet_lt measurable_const hw) (rank_pos hw hu) ?_ hb' hb1 ?_⟩
  · exact fun v x hv _ hx => pos _ x hv hx
  · exact fun v x hv _ hx => drift _ x hv hx

end ParticleReview.Slice
